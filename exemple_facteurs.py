"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex · 25 décembre 2026.
Calcul exact des facteurs de H9-facteurs.md, sans dépendance externe.
Les comparaisons d'expressions logarithmiques se font par exponentiation.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod


def scaled_value(factors, l, alpha):
    """Exponentielle de den(alpha) fois la quantité à minimiser."""
    image = prod(e // gcd(e, l) for e in factors)
    return image ** alpha.denominator * l ** alpha.numerator


def best(factors, alpha):
    k, rem = divmod(alpha.numerator, alpha.denominator)
    threshold = factors[k] if k < len(factors) else 1
    value = prod(factors[:k]) ** alpha.denominator * threshold ** rem
    return threshold, value


def check():
    # Tout l peut être remplacé par pgcd(l,e_1) sans faire croître le coût.
    # Les chaînes sont données en ordre décroissant de divisibilité.
    count = 0
    for length in range(5):
        for steps in product((1, 2, 3, 5), repeat=length):
            factors = tuple(prod(steps[k:]) for k in range(length))
            e1 = factors[0] if factors else 1
            choices = [l for l in range(1, e1 + 1) if e1 % l == 0]
            for a in range(3 * (length + 1) + 1):
                alpha = F(a, 3)
                l, predicted = best(factors, alpha)
                assert scaled_value(factors, l, alpha) == predicted
                assert predicted == min(scaled_value(factors, m, alpha) for m in choices)
                count += 1
    return count


def example():
    # Coûts en unités de log(5). Pour Q supporté sur (2+i), tout autre
    # facteur d'idéal augmente le coût ou le conserve. Il suffit de prendre
    # les valuations de 0 à 3 car 3 annule déjà tout le quotient.
    lam = (3, 2, 1)
    d, n, N = 6, 2, 1
    slopes = lam * n
    threshold = 2
    q = F(sum(a > threshold for a in slopes), d)
    alpha = q * d / N
    exact = F(sum(max(a - threshold, 0) for a in slopes), d)
    assert (q, alpha, exact) == (F(1, 3), 2, F(1, 3))
    image = [sum(max(a - v, 0) for a in lam) for v in range(4)]
    integers = [x + alpha * v for v, x in enumerate(image)]
    ideals = [x + alpha * v / n for v, x in enumerate(image)]
    assert best((125, 25, 5), alpha) == (5, 5**5)
    assert integers == [6, 5, 5, 6] and ideals == [6, 4, 3, 3]
    table = [F(2 * N, d) * z - q * threshold
             for z in [integers[0], min(integers), min(ideals)]]
    assert table == [F(4, 3), 1, exact]
    return [str(x) for x in table]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Les contrôles exigent le mode normal de Python.")
    print("Cas entiers contrôlés", check())
    print("Majorants en unités de log(5)", example())
