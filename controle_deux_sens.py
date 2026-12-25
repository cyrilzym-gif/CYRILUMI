"""CYRILUMI · 25 décembre 2026 · Cyril Szymanski avec ChatGPT et Codex.
Contrôles des calculs de H1-H9-deux-sens.md sur des profils numériques.
Ce script ne construit pas les représentations ou les réseaux arithmétiques.
"""
from fractions import Fraction as F
from itertools import product


def average(values):
    return F(sum(values), len(values))


def excess(values, t):
    return average([max(x-t, 0) for x in values])


def high(values, t):
    return sum(x >= t for x in values)


def run():
    count = equal = 0
    limits = set(range(-4, 6))
    # d_1/d_0 varie. La largeur 2..4 correspond à delta = 1/3.
    for source in product((-2, 0, 3), repeat=3):
        for mult in product((2, 3, 4), repeat=3):
            a, b = min(mult), max(mult)
            k = average(mult)
            for shifts in product((-1, 0, 2), repeat=3):
                target = [x+z for x, n, z in zip(source, mult, shifts) for _ in range(n)]
                h01, h10 = 1, 2
                m0, m1 = average(source), average(target)
                assert a <= k <= b and k == F(len(target), len(source))
                assert (b-a)/k <= 1
                assert max(target) <= max(source) + h10
                for c in limits | {m0}:
                    n0 = high(source, c)
                    lo = high(target, c-h01)
                    hi = high(target, c+h10)
                    assert lo >= a*n0
                    assert len(target)-lo <= b*(len(source)-n0)
                    assert hi <= b*n0
                    assert len(target)-hi >= a*(len(source)-n0)
                    e0 = excess(source, c)
                    bound = h01 + (b-a)/k * e0 + (b-k)/k * (c-m0)
                    assert m0-m1 <= bound
                    assert excess(target, c+h10) <= b/k * e0
                    equal += (m0-m1 == bound)
                    count += 1
    assert equal > 0
    print("Profils et seuils contrôlés", count)
    print("Égalités dans (4)", equal)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Utiliser Python sans option -O.")
    run()
