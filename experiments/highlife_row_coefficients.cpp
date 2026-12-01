// Recover top coefficients of the uniform HighLife row map.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

// Bit i holds the ith spatial position. The least significant bit after
// shrinking the cone by one position on each end is the requested output.
bool read_cone(Word rows, int time) {
    for (int age = 0; age < time; ++age)
        rows = (rows >> 1) ^ (rows | (rows >> 2));
    return (rows & 1) != 0;
}

bool coefficient(int time, Word omitted, bool symmetric) {
    std::vector<Word> slots;
    for (int position = 0; position <= 2 * time; ++position) {
        const int reflected = 2 * time - position;
        const Word here = Word{1} << position;
        const Word there = Word{1} << reflected;
        if ((omitted & here) != 0 || (symmetric && position > reflected))
            continue;
        if (symmetric && (omitted & there) != 0)
            throw std::logic_error("the omitted positions must be reflection invariant");
        slots.push_back(symmetric ? here | there : here);
    }
    bool odd = false;
    for (Word mask = 0; mask < (Word{1} << slots.size()); ++mask) {
        Word rows = 0;
        for (std::size_t i = 0; i < slots.size(); ++i)
            if ((mask & (Word{1} << i)) != 0)
                rows |= slots[i];
        odd ^= read_cone(rows, time);
    }
    return odd;
}

template <class Visitor>
void visit_clear_prefixes(Word seed, int radius, int stop, Visitor& visit) {
    if (radius == stop) {
        visit(seed);
        return;
    }
    // Add two positions on the left. This is the only new diagonal
    // constraint, since each of the earlier ones reads a shorter suffix.
    for (Word pair = 0; pair < 4; ++pair) {
        const Word extended = (seed << 2) | pair;
        if (!read_cone(extended, radius + 1))
            visit_clear_prefixes(extended, radius + 1, stop, visit);
    }
}

bool mixed_coefficient(int time) {
    const int radius = time - 2;
    const int split = std::min(radius, 8);
    std::vector<Word> prefixes;
    auto save = [&](Word word) { prefixes.push_back(word); };
    // At age zero the rightmost blocker must be dead.
    visit_clear_prefixes(0, 0, split, save);
    unsigned odd = 0;
    #pragma omp parallel for reduction(^:odd) schedule(dynamic, 8)
    for (std::size_t i = 0; i < prefixes.size(); ++i) {
        auto visit = [&](Word core) {
            // The right endpoint derivative contributes only on a clear
            // characteristic. Its remaining factor is the opposite child.
            // Its cone starts with the fixed zero left endpoint, followed by
            // the left penultimate position over which we take a difference.
            const Word child = core << 2;
            odd ^= read_cone(child, time - 1) ^ read_cone(child | 2, time - 1);
        };
        visit_clear_prefixes(prefixes[i], split, radius, visit);
    }
    return odd != 0;
}

int main(int argc, char** argv) {
    const int last = argc == 2 ? std::stoi(argv[1]) : 18;
    if (last < 2 || last > 23)
        throw std::invalid_argument("last generation must be between 2 and 23");
    for (int time = 2; time <= last; ++time) {
        const Word left_end = 1;
        const Word right_end = Word{1} << (2 * time);
        const Word ends = left_end | right_end;
        const Word neighbors = (left_end << 1) | (right_end >> 1);
        const Word mixed = left_end | (right_end >> 1);
        const bool outer = coefficient(time, ends, true);
        const bool inner = coefficient(time, neighbors, true);
        bool cross = false;
        if (time <= 8 || !(outer || inner))
            cross = mixed_coefficient(time);
        if (time <= 8 &&
            (outer != coefficient(time, ends, false) ||
             inner != coefficient(time, neighbors, false) ||
             cross != coefficient(time, mixed, false)))
            throw std::logic_error("characteristic or mirror reduction disagrees with direct replay");

        if (outer || inner || cross) {
            if (time == 18 || time == 23)
                throw std::logic_error("a candidate maximum coefficient was unexpectedly nonzero");
            std::cout << "generation " << time << ": degree " << 2 * time - 1 << '\n';
        } else {
            const Word center = Word{1} << time;
            const bool lower = coefficient(time, ends | center, true) ||
                               coefficient(time, neighbors | center, true);
            if ((time != 18 && time != 23) || !lower)
                throw std::logic_error("unexpected degree drop");
            std::cout << "generation " << time << ": degree " << 2 * time - 2
                      << " (four top coefficients vanish)\n";
        }
    }
}
