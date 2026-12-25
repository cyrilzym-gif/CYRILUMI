"""CYRILUMI · Vérifier deux exemples de la note H3-H4-H9-orbites.md.
Cyril Szymanski avec ChatGPT et Codex. Python 3, bibliothèque standard.
Le calcul est exact sur des triplets entiers. Il ne teste aucune famille de zéros.
"""

from itertools import permutations

identity = (0, 1, 2)
swap12 = (1, 0, 2)
swap23 = (0, 2, 1)
group = set(permutations(identity))
subgroup = (identity, swap12)
v = (1, 1, -2)
w = (1, -1, 0)


def compose(g, h):
    """Le produit gh agit en appliquant h puis g."""
    return tuple(g[h[i]] for i in identity)


def act(g, x):
    y = [0, 0, 0]
    for i in identity:
        y[g[i]] = x[i]
    return tuple(y)


def average_sum(x):
    """Somme non divisée de l'identité et de la transposition (12)."""
    return tuple(a + b for a, b in zip(x, act(swap12, x)))


def in_line(x, step):
    return x[0] % step == 0 and x == tuple(x[0] * a for a in v)


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def main():
    blocks = {
        d: {compose(compose(h, d), k) for h in subgroup for k in subgroup}
        for d in (identity, swap23)
    }
    check(blocks[identity].isdisjoint(blocks[swap23]), "Chevauchement")
    check(set.union(*blocks.values()) == group, "Couverture incomplète")
    for d, block in blocks.items():
        check(len(block) in (2, 4), "Taille de classe")
        for g in block:
            y = average_sum(act(g, v))
            check(in_line(y, 2) == (d == identity), "Inclusion directe")
            check(in_line(tuple(2 * a for a in y), 2), "Inclusion après indice")
            compatible = all(
                k == identity
                for h in subgroup for k in subgroup
                if compose(h, g) == compose(g, k)
            )
            z = average_sum(act(g, w))
            check(compatible == (d == swap23), "Compatibilité des caractères")
            check((z == (0, 0, 0)) == (not compatible), "Annulation")
            check(in_line(z, 1), "Ligne entière")
    for d in blocks:
        print("classe", d, "taille", len(blocks[d]),
              "somme sur v", average_sum(act(d, v)),
              "somme sur w", average_sum(act(d, w)))
    print("OK pour les six permutations et les deux générateurs.")


if __name__ == "__main__":
    main()
