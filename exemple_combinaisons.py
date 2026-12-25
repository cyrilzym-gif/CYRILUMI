"""CYRILUMI · 25 décembre 2026 · Exemple fini pour la séparation de H9.

Cyril Szymanski avec ChatGPT et Codex. Python standard, calcul exact.
Exécuter sans -O. Vérifie des identités matricielles sur D8 × C2,
sans prétendre réaliser une famille arithmétique de la réduction.
"""
from fractions import Fraction as Q
from itertools import product


def transpose(A):
    return tuple(zip(*A))


def mul(A, B):
    assert len(A[0]) == len(B)
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in transpose(B))
                 for row in A)


def add(A, B):
    assert len(A) == len(B) and len(A[0]) == len(B[0])
    return tuple(tuple(x+y for x, y in zip(a, b)) for a, b in zip(A, B))


def scale(t, A):
    return tuple(tuple(t*x for x in row) for row in A)


def diag(*xs):
    return tuple(tuple(x if i == j else 0 for j in range(len(xs))) for i, x in enumerate(xs))


def det2(A):
    return A[0][0]*A[1][1] - A[0][1]*A[1][0]


def check():
    if not __debug__:
        raise RuntimeError("Les assertions sont nécessaires. Relancer sans -O.")
    e = diag(1, 1, 1, 1)
    r = ((0, -1, 0, 0), (1, 0, 0, 0), (0, 0, 0, -1), (0, 0, 1, 0))
    s = diag(1, -1, 1, -1)
    z = diag(1, 1, -1, -1)
    sz = mul(s, z)
    rr = mul(r, r)
    group = {mul(mul(a, b), c) for a, b, c in
             product((e, r, rr, mul(rr, r)), (e, s), (e, z))}
    assert len(group) == 16
    assert all(mul(a, b) in group for a in group for b in group)
    assert all(mul(transpose(a), a) == e for a in group)
    assert all(mul(a, z) == mul(z, a) for a in group)
    assert mul(s, s) == mul(sz, sz) == e and s != e and sz != e
    J0 = ((1, 0), (0, 0), (0, 1), (0, 0))
    J1 = ((1, 0), (0, 0), (0, 0), (0, 1))
    for J, h in ((J0, s), (J1, sz)):
        assert mul(transpose(J), J) == diag(1, 1)
        assert scale(2, mul(J, transpose(J))) == add(e, h)
    p0 = scale(Q(1, 2), add(e, s))
    projections = [scale(Q(1, 2), add(e, scale(t, z))) for t in (1, -1)]
    for J in (J0, J1):
        assert [mul(transpose(J), mul(p, J)) for p in projections] == [
            diag(1, 0), diag(0, 1)]
    maps = {}
    for g in group:
        rhs = scale(2, mul(p0, mul(g, J1)))
        f = mul(transpose(J0), rhs)
        assert mul(J0, f) == rhs
        assert det2(f) == 0
        assert mul(transpose(f), f) in (diag(4, 0), diag(0, 4))
        maps[g] = f
    assert set(maps.values()) == {diag(2, 0), diag(-2, 0), diag(0, 2), diag(0, -2)}
    F = add(maps[e], scale(-1, maps[r]))
    assert F == diag(2, 2)
    assert scale(Q(1, 6), F) == diag(Q(1, 3), Q(1, 3))
    assert det2(scale(Q(1, 6), F)) == Q(1, 9)
    print("G = 16, h0 = h1 = 2, N = 1")
    print("16 applications de rang 1, norme au carré 4")
    print("f(e) - f(r) = 2 I, déterminant 4")
    print("(f(e) - f(r))/6 = I/3, déterminant 1/9")


if __name__ == "__main__":
    check()
