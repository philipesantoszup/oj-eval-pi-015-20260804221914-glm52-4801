// File Storage: persistent on-disk B+ tree key-value store.
// Composite key = (index string up to 64 bytes, int value).
//   insert(index, value): add (index,value) pair
//   delete(index, value): remove pair if exists
//   find(index): output all values for index in ascending order, or "null"
// Data persists across program runs via data.bin.

#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <climits>
#include <string>
#include <unordered_map>
#include <list>

using namespace std;

static const uint32_t PAGE_SIZE = 4096;
static const char* DBFILE = "data.bin";

// Key: 1 byte len + 64 bytes content + 4 bytes value (serialized 69 bytes)
struct Key {
    uint8_t len;
    char s[64];
    int32_t val;
};

static int cmpIndex(const Key& a, const Key& b) {
    int l = a.len < b.len ? a.len : b.len;
    int c = memcmp(a.s, b.s, l);
    if (c != 0) return c < 0 ? -1 : 1;
    if (a.len != b.len) return a.len < b.len ? -1 : 1;
    return 0;
}

static int cmpKey(const Key& a, const Key& b) {
    int c = cmpIndex(a, b);
    if (c != 0) return c;
    if (a.val != b.val) return a.val < b.val ? -1 : 1;
    return 0;
}

// B+ tree parameters
static const int MAXLEAF = 58;
static const int MINLEAF = 29;
static const int MAXINT  = 54;
static const int MININT  = 27;
static const int MAXK   = 60;       // in-memory array capacity (>= max transient)

struct Node {
    int type;                 // 0 leaf, 1 internal
    int count;
    uint32_t next;           // leaf next-pointer (0 = none)
    Key keys[MAXK];
    uint32_t children[MAXK + 1];
    uint32_t page;
    bool dirty;
};

// ---------------- file IO ----------------
static FILE* fp = nullptr;
static uint32_t h_root = 0, h_free = 0, h_npages = 0;
static uint8_t serBuf[PAGE_SIZE];

static void writePageRaw(uint32_t page, const uint8_t* buf) {
    fseek(fp, (long)page * PAGE_SIZE, SEEK_SET);
    fwrite(buf, 1, PAGE_SIZE, fp);
}

static bool readPageRaw(uint32_t page, uint8_t* buf) {
    fseek(fp, (long)page * PAGE_SIZE, SEEK_SET);
    size_t r = fread(buf, 1, PAGE_SIZE, fp);
    if (r != PAGE_SIZE) memset(buf + r, 0, PAGE_SIZE - r);
    return r == PAGE_SIZE;
}

static void serializeNode(const Node& n, uint8_t* buf) {
    memset(buf, 0, PAGE_SIZE);
    buf[0] = (uint8_t)n.type;
    buf[1] = (uint8_t)(n.count & 0xFF);
    buf[2] = (uint8_t)((n.count >> 8) & 0xFF);
    buf[3] = (uint8_t)(n.next & 0xFF);
    buf[4] = (uint8_t)((n.next >> 8) & 0xFF);
    buf[5] = (uint8_t)((n.next >> 16) & 0xFF);
    buf[6] = (uint8_t)((n.next >> 24) & 0xFF);
    size_t off = 7;
    if (n.type == 0) {
        for (int i = 0; i < n.count; i++) {
            buf[off++] = n.keys[i].len;
            memcpy(buf + off, n.keys[i].s, 64); off += 64;
            int32_t v = n.keys[i].val;
            memcpy(buf + off, &v, 4); off += 4;
        }
    } else {
        for (int i = 0; i <= n.count; i++) {
            uint32_t c = n.children[i];
            memcpy(buf + off, &c, 4); off += 4;
        }
        for (int i = 0; i < n.count; i++) {
            buf[off++] = n.keys[i].len;
            memcpy(buf + off, n.keys[i].s, 64); off += 64;
            int32_t v = n.keys[i].val;
            memcpy(buf + off, &v, 4); off += 4;
        }
    }
}

static Node* deserializeNode(uint32_t page, const uint8_t* buf) {
    Node* n = new Node();
    n->page = page;
    n->dirty = false;
    n->type = buf[0];
    n->count = buf[1] | (buf[2] << 8);
    n->next  = buf[3] | (buf[4] << 8) | (buf[5] << 16) | ((uint32_t)buf[6] << 24);
    size_t off = 7;
    if (n->type == 0) {
        for (int i = 0; i < n->count; i++) {
            n->keys[i].len = buf[off++];
            memcpy(n->keys[i].s, buf + off, 64); off += 64;
            int32_t v; memcpy(&v, buf + off, 4); off += 4;
            n->keys[i].val = v;
        }
    } else {
        for (int i = 0; i <= n->count; i++) {
            uint32_t c; memcpy(&c, buf + off, 4); off += 4;
            n->children[i] = c;
        }
        for (int i = 0; i < n->count; i++) {
            n->keys[i].len = buf[off++];
            memcpy(n->keys[i].s, buf + off, 64); off += 64;
            int32_t v; memcpy(&v, buf + off, 4); off += 4;
            n->keys[i].val = v;
        }
    }
    return n;
}

// ---------------- page cache (LRU) ----------------
static list<pair<uint32_t, Node*>> cacheList;
static unordered_map<uint32_t, list<pair<uint32_t, Node*>>::iterator> cacheMap;
static const size_t CACHE_CAP = 150;

static void evictOne() {
    if (cacheList.empty()) return;
    auto& back = cacheList.back();
    Node* n = back.second;
    if (n->dirty) {
        serializeNode(*n, serBuf);
        writePageRaw(n->page, serBuf);
    }
    cacheMap.erase(back.first);
    delete n;
    cacheList.pop_back();
}

static void cacheInvalidate(uint32_t page) {
    auto it = cacheMap.find(page);
    if (it != cacheMap.end()) {
        delete it->second->second;
        cacheList.erase(it->second);
        cacheMap.erase(it);
    }
}

static Node* loadNode(uint32_t page) {
    auto it = cacheMap.find(page);
    if (it != cacheMap.end()) {
        cacheList.splice(cacheList.begin(), cacheList, it->second);
        return it->second->second;
    }
    readPageRaw(page, serBuf);
    Node* n = deserializeNode(page, serBuf);
    cacheList.emplace_front(page, n);
    cacheMap[page] = cacheList.begin();
    if (cacheList.size() > CACHE_CAP) evictOne();
    return n;
}

static void markDirty(Node* n) { n->dirty = true; }

// ---------------- header / allocation ----------------
static void writeHeader() {
    uint8_t b[PAGE_SIZE]; memset(b, 0, PAGE_SIZE);
    memcpy(b, "BPT1", 4);
    memcpy(b + 4, &h_root, 4);
    memcpy(b + 8, &h_free, 4);
    memcpy(b + 12, &h_npages, 4);
    writePageRaw(0, b);
}

static void readHeader() {
    uint8_t b[PAGE_SIZE];
    fseek(fp, 0, SEEK_SET);
    size_t r = fread(b, 1, PAGE_SIZE, fp);
    if (r < PAGE_SIZE) memset(b + r, 0, PAGE_SIZE - r);
    if (r >= 16 && memcmp(b, "BPT1", 4) == 0) {
        memcpy(&h_root, b + 4, 4);
        memcpy(&h_free, b + 8, 4);
        memcpy(&h_npages, b + 12, 4);
    } else {
        h_root = 0; h_free = 0; h_npages = 1;
        writeHeader();
    }
}

static uint32_t allocPage() {
    if (h_free != 0) {
        uint32_t p = h_free;
        uint8_t b[4];
        fseek(fp, (long)p * PAGE_SIZE, SEEK_SET);
        size_t r = fread(b, 1, 4, fp);
        if (r != 4) h_free = 0;
        else memcpy(&h_free, b, 4);
        writeHeader();
        return p;
    }
    uint32_t p = h_npages++;
    uint8_t b[PAGE_SIZE]; memset(b, 0, PAGE_SIZE);
    writePageRaw(p, b);
    writeHeader();
    return p;
}

static void freePage(uint32_t p) {
    cacheInvalidate(p);
    uint8_t b[4];
    memcpy(b, &h_free, 4);
    fseek(fp, (long)p * PAGE_SIZE, SEEK_SET);
    fwrite(b, 1, 4, fp);
    h_free = p;
    writeHeader();
}

static Node* newNode(int type) {
    uint32_t p = allocPage();
    Node* n = new Node();
    n->type = type; n->count = 0; n->next = 0; n->page = p; n->dirty = true;
    cacheList.emplace_front(p, n);
    cacheMap[p] = cacheList.begin();
    if (cacheList.size() > CACHE_CAP) evictOne();
    return n;
}

static void flushCache() {
    for (auto& pr : cacheList) {
        Node* n = pr.second;
        if (n->dirty) {
            serializeNode(*n, serBuf);
            writePageRaw(n->page, serBuf);
            n->dirty = false;
        }
    }
}

// ---------------- B+ tree ops ----------------
struct Split { Key key; uint32_t page; bool valid; };

static Split splitLeaf(Node* n) {
    int total = n->count;
    int mid = total / 2;
    Node* r = newNode(0);
    r->count = total - mid;
    for (int i = 0; i < r->count; i++) r->keys[i] = n->keys[mid + i];
    n->count = mid;
    r->next = n->next;
    n->next = r->page;
    markDirty(n); markDirty(r);
    Split s; s.key = r->keys[0]; s.page = r->page; s.valid = true;
    return s;
}

static Split splitInternal(Node* n) {
    int total = n->count;
    int leftCount = total / 2;
    Node* r = newNode(1);
    r->count = total - leftCount - 1;
    Key promote = n->keys[leftCount];
    for (int i = 0; i < r->count; i++) r->keys[i] = n->keys[leftCount + 1 + i];
    for (int i = 0; i <= r->count; i++) r->children[i] = n->children[leftCount + 1 + i];
    n->count = leftCount;
    markDirty(n); markDirty(r);
    Split s; s.key = promote; s.page = r->page; s.valid = true;
    return s;
}

static Split insertRec(uint32_t page, const Key& key) {
    Node* n = loadNode(page);
    if (n->type == 0) {
        int i = 0;
        while (i < n->count && cmpKey(n->keys[i], key) < 0) i++;
        for (int j = n->count; j > i; j--) n->keys[j] = n->keys[j - 1];
        n->keys[i] = key;
        n->count++;
        markDirty(n);
        if (n->count > MAXLEAF) return splitLeaf(n);
        return {Key{}, 0, false};
    } else {
        int i = 0;
        while (i < n->count && cmpKey(n->keys[i], key) <= 0) i++;
        Split s = insertRec(n->children[i], key);
        if (!s.valid) return s;
        for (int j = n->count; j > i; j--) {
            n->keys[j] = n->keys[j - 1];
            n->children[j + 1] = n->children[j];
        }
        n->keys[i] = s.key;
        n->children[i + 1] = s.page;
        n->count++;
        markDirty(n);
        if (n->count > MAXINT) return splitInternal(n);
        return {Key{}, 0, false};
    }
}

static void insert(const Key& key) {
    if (h_root == 0) {
        Node* r = newNode(0);
        r->keys[0] = key; r->count = 1; markDirty(r);
        h_root = r->page;
        writeHeader();
        return;
    }
    Split s = insertRec(h_root, key);
    if (s.valid) {
        Node* r = newNode(1);
        r->count = 1;
        r->keys[0] = s.key;
        r->children[0] = h_root;
        r->children[1] = s.page;
        markDirty(r);
        h_root = r->page;
        writeHeader();
    }
}

static void mergeNodes(Node* dest, Node* src, const Key& sep) {
    if (dest->type == 0) {
        for (int i = 0; i < src->count; i++) dest->keys[dest->count + i] = src->keys[i];
        dest->count += src->count;
        dest->next = src->next;
        markDirty(dest);
    } else {
        dest->keys[dest->count] = sep;
        for (int i = 0; i < src->count; i++) dest->keys[dest->count + 1 + i] = src->keys[i];
        for (int i = 0; i <= src->count; i++) dest->children[dest->count + 1 + i] = src->children[i];
        dest->count += src->count + 1;
        markDirty(dest);
    }
}

static bool fixUnderflow(Node* n, int i) {
    Node* c = loadNode(n->children[i]);
    int minCount = (c->type == 0) ? MINLEAF : MININT;
    // borrow from left
    if (i > 0) {
        Node* l = loadNode(n->children[i - 1]);
        if (l->count > minCount) {
            if (c->type == 0) {
                for (int j = c->count; j > 0; j--) c->keys[j] = c->keys[j - 1];
                c->keys[0] = l->keys[l->count - 1];
                l->count--; c->count++;
                n->keys[i - 1] = c->keys[0];
            } else {
                for (int j = c->count; j > 0; j--) c->keys[j] = c->keys[j - 1];
                for (int j = c->count + 1; j > 0; j--) c->children[j] = c->children[j - 1];
                c->keys[0] = n->keys[i - 1];
                c->children[0] = l->children[l->count];
                n->keys[i - 1] = l->keys[l->count - 1];
                l->count--; c->count++;
            }
            markDirty(l); markDirty(c); markDirty(n);
            return false;
        }
    }
    // borrow from right
    if (i < n->count) {
        Node* r = loadNode(n->children[i + 1]);
        if (r->count > minCount) {
            if (c->type == 0) {
                c->keys[c->count] = r->keys[0];
                for (int j = 0; j < r->count - 1; j++) r->keys[j] = r->keys[j + 1];
                r->count--; c->count++;
                n->keys[i] = r->keys[0];
            } else {
                c->keys[c->count] = n->keys[i];
                c->children[c->count + 1] = r->children[0];
                n->keys[i] = r->keys[0];
                for (int j = 0; j < r->count - 1; j++) r->keys[j] = r->keys[j + 1];
                for (int j = 0; j < r->count; j++) r->children[j] = r->children[j + 1];
                r->count--; c->count++;
            }
            markDirty(r); markDirty(c); markDirty(n);
            return false;
        }
    }
    // merge
    if (i > 0) {
        Node* l = loadNode(n->children[i - 1]);
        mergeNodes(l, c, n->keys[i - 1]);
        for (int j = i - 1; j < n->count - 1; j++) n->keys[j] = n->keys[j + 1];
        for (int j = i; j < n->count; j++) n->children[j] = n->children[j + 1];
        n->count--;
        markDirty(n);
        freePage(c->page);
        return n->count < MININT;
    } else {
        Node* r = loadNode(n->children[i + 1]);
        mergeNodes(c, r, n->keys[i]);
        for (int j = i; j < n->count - 1; j++) n->keys[j] = n->keys[j + 1];
        for (int j = i + 1; j < n->count; j++) n->children[j] = n->children[j + 1];
        n->count--;
        markDirty(n);
        freePage(r->page);
        return n->count < MININT;
    }
}

static bool removeRec(uint32_t page, const Key& key, bool& removed) {
    Node* n = loadNode(page);
    if (n->type == 0) {
        int i = 0;
        while (i < n->count && cmpKey(n->keys[i], key) < 0) i++;
        if (i < n->count && cmpKey(n->keys[i], key) == 0) {
            for (int j = i; j < n->count - 1; j++) n->keys[j] = n->keys[j + 1];
            n->count--;
            markDirty(n);
            removed = true;
        } else {
            removed = false;
        }
        return n->count < MINLEAF;
    } else {
        int i = 0;
        while (i < n->count && cmpKey(n->keys[i], key) <= 0) i++;
        bool childUnder = removeRec(n->children[i], key, removed);
        if (!childUnder) return false;
        return fixUnderflow(n, i);
    }
}

static void remove(const Key& key) {
    if (h_root == 0) return;
    bool removed = false;
    bool under = removeRec(h_root, key, removed);
    if (under) {
        Node* r = loadNode(h_root);
        if (r->type == 1 && r->count == 0) {
            uint32_t newroot = r->children[0];
            freePage(h_root);
            h_root = newroot;
            writeHeader();
        } else if (r->type == 0 && r->count == 0) {
            freePage(h_root);
            h_root = 0;
            writeHeader();
        }
    }
}

// ---------------- output buffer ----------------
static char outbuf[1 << 16];
static size_t outlen = 0;
static void flushOut() { if (outlen) { fwrite(outbuf, 1, outlen, stdout); outlen = 0; } }
static void outChar(char c) { if (outlen >= sizeof(outbuf)) flushOut(); outbuf[outlen++] = c; }
static void outUInt(uint32_t v) {
    char tmp[12]; int l = 0;
    if (v == 0) tmp[l++] = '0';
    else { while (v) { tmp[l++] = (char)('0' + v % 10); v /= 10; } }
    while (l) outChar(tmp[--l]);
}

static void find(const Key& target) {
    if (h_root == 0) {
        outChar('n'); outChar('u'); outChar('l'); outChar('l'); outChar('\n');
        return;
    }
    uint32_t page = h_root;
    Node* n = loadNode(page);
    while (n->type == 1) {
        int i = 0;
        while (i < n->count && cmpKey(n->keys[i], target) <= 0) i++;
        page = n->children[i];
        n = loadNode(page);
    }
    bool found = false;
    while (true) {
        for (int i = 0; i < n->count; i++) {
            int c = cmpIndex(n->keys[i], target);
            if (c == 0) {
                if (found) outChar(' ');
                found = true;
                outUInt((uint32_t)n->keys[i].val);
            } else if (c > 0) {
                goto done;
            }
        }
        if (n->next == 0) break;
        n = loadNode(n->next);
    }
done:
    if (!found) {
        outChar('n'); outChar('u'); outChar('l'); outChar('l');
    }
    outChar('\n');
}

// ---------------- input ----------------
static inline int rc() { return getchar_unlocked(); }

static int readToken(char* buf) {
    int c, len = 0;
    do { c = rc(); } while (c == ' ' || c == '\n' || c == '\r' || c == '\t');
    if (c == EOF) return -1;
    while (c != EOF && c != ' ' && c != '\n' && c != '\r' && c != '\t') {
        if (len < 127) buf[len++] = (char)c;
        c = rc();
    }
    buf[len] = 0;
    return len;
}

static long long readInt() {
    int c;
    do { c = rc(); } while (c == ' ' || c == '\n' || c == '\r' || c == '\t');
    long long v = 0;
    while (c >= '0' && c <= '9') { v = v * 10 + (c - '0'); c = rc(); }
    return v;
}

int main() {
    fp = fopen(DBFILE, "r+b");
    if (!fp) fp = fopen(DBFILE, "w+b");
    readHeader();

    long long n = readInt();
    char cmd[128], idx[128];
    for (long long t = 0; t < n; t++) {
        if (readToken(cmd) < 0) break;
        if (cmd[0] == 'i') {
            int ilen = readToken(idx);
            long long val = readInt();
            Key k;
            k.len = (uint8_t)(ilen > 64 ? 64 : ilen);
            memcpy(k.s, idx, k.len);
            if (k.len < 64) k.s[k.len] = 0;
            k.val = (int32_t)val;
            insert(k);
        } else if (cmd[0] == 'd') {
            int ilen = readToken(idx);
            long long val = readInt();
            Key k;
            k.len = (uint8_t)(ilen > 64 ? 64 : ilen);
            memcpy(k.s, idx, k.len);
            if (k.len < 64) k.s[k.len] = 0;
            k.val = (int32_t)val;
            remove(k);
        } else { // find
            int ilen = readToken(idx);
            Key k;
            k.len = (uint8_t)(ilen > 64 ? 64 : ilen);
            memcpy(k.s, idx, k.len);
            if (k.len < 64) k.s[k.len] = 0;
            k.val = INT_MIN;
            find(k);
        }
    }

    flushCache();
    flushOut();
    fflush(stdout);
    fclose(fp);
    return 0;
}
