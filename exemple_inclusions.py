"""CYRILUMI · 25 décembre 2026 · Limite des inclusions entre réseaux.

Cyril Szymanski avec ChatGPT et Codex. Calcul matriciel exact, Python standard.
Le raisonnement sur les pentes figure dans H9-matrices.md.
"""
from fractions import Fraction as Q
from itertools import product


def diag(x, y, z):
    return ((x, 0, 0), (0, y, 0), (0, 0, z))


def dot(v, w):
    return sum(x*y for x, y in zip(v, w))


def apply(A, x):
    return tuple(dot(r, x) for r in A)


def mul(A, B):
    return tuple(apply(tuple(zip(*B)), row) for row in A)


def trace(A):
    return sum(A[j][j] for j in range(3))


def sum_action(H, x):
    return tuple(map(sum, zip(*(apply(h, x) for h in H))))


def check():
    if not __debug__:
        raise RuntimeError("Les assertions sont nécessaires. Relancer sans -O.")
    e = diag(1, 1, 1)
    r = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    h = diag(1, -1, -1)
    H0, H1 = {e, r, mul(r, r)}, {e, h}
    signs = {diag(a, b, a*b) for a, b in product((1, -1), repeat=2)}
    G = {mul(x, y) for x in signs for y in H0}
    assert len(G) == 12 and len(H0) == 3 and len(H1) == 2
    for H in (H0, H1, G):
        assert H <= G and all(mul(x, y) in H for x in H for y in H)
    assert all(mul(tuple(zip(*a)), a) == e for a in G)
    assert sum(trace(g)**2 for g in G) == len(G)
    assert all(sum(trace(g) for g in H) == len(H) for H in (H0, H1))
    u, v = (1, 1, 1), (1, 0, 0)
    assert all(apply(g, u) == u for g in H0)
    assert all(apply(g, v) == v for g in H1)
    assert sum_action(H0, v) == u
    assert u[0] % 3 != 0
    assert all(sum_action(H0, apply(g, v)) in (u, (-1, -1, -1)) for g in G)
    target = Q(3**2 * dot(u, u), len(H0))
    source = Q(dot(v, v), len(H1))
    assert target/source == 18 > len(G) >= len(H0)**2 > len(H0)*len(H1)
    print("G = 12, h0 = 3, h1 = 2, N = 1")
    print("3p0(v) = (1,1,1), hors du réseau de base")
    print("Rapport des carrés des normes des générateurs =", target/source)


if __name__ == "__main__":
    check()
