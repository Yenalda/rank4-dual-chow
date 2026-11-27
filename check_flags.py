"""Independently enumerate flats from the rank function on small ground sets."""

from itertools import product
from math import comb


def gamma_from_counts(n, lines, planes, point_line, point_plane, line_plane, triples):
    return (triples - point_line - point_plane - line_plane + n + lines + planes - 1,
            point_plane + line_plane - n - lines - 2 * planes + 2,
            point_line - n - lines + 1, lines - 1)


def explicit_flags(m, t):
    n = m + t
    long_line = (1 << m) - 1

    def rank(mask):
        return min(4, min(2, (mask & long_line).bit_count()) + (mask >> m).bit_count())

    flats = {2: [], 3: []}
    for mask in range(1 << n):
        r = rank(mask)
        if r in flats and all(rank(mask | (1 << v)) > r for v in range(n) if not mask >> v & 1):
            flats[r].append(mask)
    line_plane = [(line, plane) for line in flats[2] for plane in flats[3] if line & plane == line]
    return gamma_from_counts(n, len(flats[2]), len(flats[3]), sum(map(int.bit_count, flats[2])),
                             sum(map(int.bit_count, flats[3])), len(line_plane),
                             sum(line.bit_count() for line, _ in line_plane))


def main():
    for m, t in product(range(2, 8), repeat=2):
        lines = comb(t, 2) + m * t + 1
        planes = comb(t, 3) + m * comb(t, 2) + t
        expected = (planes + (m - 1) * t - lines + 1,
                    4 * planes + (2 * m - 5) * t - lines - m + 2,
                    lines - t - 1, lines - 1)
        actual = explicit_flags(m, t)
        if expected != actual:
            raise AssertionError((m, t, expected, actual))
    print("36 matroids: flag formulas checked against enumeration from the rank function.")


if __name__ == "__main__":
    main()
