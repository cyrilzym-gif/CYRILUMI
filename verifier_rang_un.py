"""Contrôle du critère de divisibilité sur des réseaux de rang un.
Les exemples ne prétendent pas construire les familles de CYRILUMI.
Python standard, entiers et fractions exacts uniquement.
"""
from fractions import Fraction


def valuation(n, p):
    """Ici n est strictement positif et p est premier."""
    assert n > 0 and p >= 2
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def support(n):
    assert n >= 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def local(y, c, m, p):
    """y/c appartient à m Z_(p) exactement quand p ne divise pas le dénominateur réduit."""
    return Fraction(y, c * m).denominator % p != 0


def example(twist):
    # G = H = H0 = C2, action et caractères triviaux, A = Z, I = J = id.
    # B_p = 2Z pour p = twist et Z pour les autres places, avant localisation.
    m = 2 ** valuation(2, twist)
    y, c = 2, 2
    assert y % m == 0
    ok = all(local(y, c, 2 if p == twist else 1, p) for p in support(c))
    assert ok == (1 % m == 0)
    print(f"Place modifiée {twist}, réseau recollé {m}Z, ancien test vrai, test ajouté {ok}")
    return ok


assert example(3)
assert not example(2)
# Tous les y sont des témoins dans B = mZ. Le cas nul est inclus.
cases = success = 0
for m in range(1, 21):
    for c in range(1, 65):
        primes = tuple(support(c))
        for t in range(-65, 66):
            y = m * t
            direct = y % (c * m) == 0
            limited = all(local(y, c, m, p) for p in primes)
            assert direct == limited, (m, c, y, direct, limited)
            cases += 1
            success += limited
print(f"{cases} comparaisons exactes, {success} positives, {cases-success} négatives, 0 écart.")
