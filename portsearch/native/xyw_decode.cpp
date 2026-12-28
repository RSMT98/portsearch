// Decode already replayed x/y/w trees. Echo the skeleton_check record stream
// (x/y, little-endian count), then concatenate the partial records' w tuples.
// This is not a proof checker: Python requires BOTH streams to agree per case.
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <vector>

namespace {
constexpr int sources[] = {0, 1, 2, 15, 16, 17, 18, 19, 20};
constexpr int targets[] = {6, 7, 8, 15, 16, 17};
constexpr unsigned whole = 40320;

int byte() {
    int c = std::getchar();
    if (c == EOF) throw std::runtime_error("truncated tree");
    return c;
}

void overlaps() {
    int steps = byte();
    if (steps == 255) throw std::runtime_error("bad overlap length");
    unsigned char data[254 * 5];
    std::size_t n = steps * 5;
    if (n && std::fread(data, 1, n, stdin) != n) throw std::runtime_error("truncated overlaps");
}

struct Decoder {
    bool singleton;
    bool open_root = false;
    std::array<unsigned char, 6> w{};
    std::vector<unsigned char> partial;

    explicit Decoder(bool v3) : singleton(v3) {}

    // Follow *incoming* edges from the proposed source, the reverse of the
    // checker's path contraction. Only targets 15..17 are also sources.
    bool closes_cycle(int s, int t) const {
        while (s >= 15 && s < t) s = w[3 + s - 15];
        return s == t;
    }

    void tree(int depth, unsigned used, bool acyclic, bool read_node) {
        int op = read_node ? byte() : 0;
        if (op == 7 && singleton && !depth) {
            overlaps();  // Project once; the next node is still the root.
            op = byte();
        }
        switch (op) {
        case 0:
            if (!acyclic) return;
            if (!depth) {
                open_root = true;
                return;
            }
            if (depth == 6) {
                partial.insert(partial.end(), w.begin(), w.end());
                return;
            }
            break;  // Expand a short open prefix without consuming proof bytes.
        case 2:
            if (depth == 6) throw std::runtime_error("split beyond w targets");
            break;
        case 3: case 4: case 5:
            return;
        case 6: case 8:
            if (!singleton || depth) throw std::runtime_error("misplaced refinement");
            [[fallthrough]];
        case 1:
            overlaps();
            return;
        default:
            throw std::runtime_error("unsupported tree opcode");
        }
        // Split children include cyclic branches. Consume those subtrees too,
        // but never emit their open leaves. Increasing choices give tuple order.
        for (int s : sources) {
            unsigned bit = 1u << s;
            if (used & bit) continue;
            w[depth] = static_cast<unsigned char>(s);
            tree(depth + 1, used | bit, acyclic && !closes_cycle(s, targets[depth]), op == 2);
        }
    }

    unsigned record() {
        auto start = partial.size();
        open_root = false;
        tree(0, 0, true, true);
        if (open_root) return whole;
        auto count = (partial.size() - start) / w.size();
        if (count > whole) throw std::runtime_error("excess open w assignments");
        if (count == whole) partial.resize(start);
        return static_cast<unsigned>(count);
    }
};
} // namespace

int main(int argc, char** argv) {
    bool singleton = argc == 2 && std::strcmp(argv[1], "singleton") == 0;
    if (argc != 1 && !singleton) return 2;
    Decoder decoder(singleton);
    try {
        unsigned char row[22];
        for (;;) {
            auto n = std::fread(row, 1, 18, stdin);
            if (std::ferror(stdin)) throw std::runtime_error("input error");
            if (!n && std::feof(stdin)) break;
            if (n != 18) throw std::runtime_error("truncated x/y assignment");
            unsigned count = decoder.record();
            for (int i = 0; i < 4; ++i) row[18+i] = static_cast<unsigned char>(count >> (8*i));
            if (std::fwrite(row, 1, sizeof row, stdout) != sizeof row) return 1;
        }
        const auto& data = decoder.partial;
        if (!data.empty() && std::fwrite(data.data(), 1, data.size(), stdout) != data.size()) return 1;
        if (std::fflush(stdout) != 0) return 1;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "xyw_decode: %s\n", e.what());
        return 1;
    }
}
