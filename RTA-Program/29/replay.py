"""Small exhaustive tests of the finite criterion in Proposition 5."""
from functools import lru_cache
from itertools import product

X, Y = "x", "y"


def trees(leaves, symbols, depth):
    result = set(leaves)
    for _ in range(depth):
        old = tuple(result)
        for f, arity in symbols:
            result.update((f,) + args for args in product(old, repeat=arity))
    return result


@lru_cache(None)
def parts(t):
    if isinstance(t, str):
        return frozenset()
    return frozenset(t[1:]).union(*(parts(c) for c in t[1:]))


@lru_cache(None)
def height(t):
    return 0 if isinstance(t, str) else 1 + max(map(height, t[1:]))


def subst(t, env):
    if isinstance(t, str):
        return env.get(t, t)
    return (t[0],) + tuple(subst(c, env) for c in t[1:])


def finite_test(s, t, constants, symbols):
    if t in parts(s):
        return True
    if len(constants) != 1 or height(s) <= height(t):
        return False
    a = constants[0]
    if t == a:
        return True
    if len(symbols) != 1:
        return False
    f, arity = symbols[0]
    if arity == 1:
        return not ({X, Y} & (parts(t) | {t}))
    return t == (f,) + (a,) * arity


def check(constants, symbols, depth, bound):
    domain = tuple(trees(constants + (X, Y), symbols, depth))
    instances = tuple(trees(constants, symbols, bound))
    possible = [set(range(len(domain))) for _ in domain]
    for x, y in product(instances, repeat=2):
        values = [subst(t, {X: x, Y: y}) for t in domain]
        for i, v in enumerate(values):
            sub = parts(v)
            possible[i] = {j for j in possible[i] if values[j] in sub}
    for i, s in enumerate(domain):
        for j, t in enumerate(domain):
            assert finite_test(s, t, constants, symbols) == (j in possible[i]), (s, t)
    return len(domain) ** 2, len(instances) ** 2


if __name__ == "__main__":
    total = 0
    for signature in [
        (("a",), (), 0, 0),
        (("a", "b"), (), 0, 0),
        (("a",), (("h", 1),), 4, 5),
        (("a", "b"), (("h", 1),), 3, 4),
        (("a",), (("h", 1), ("g", 1)), 2, 3),
        (("a",), (("h", 2),), 2, 3),
        (("a", "b"), (("h", 2),), 1, 2),
        (("a",), (("h", 2), ("g", 1)), 1, 2),
        (("a",), (("h", 3),), 1, 2),
    ]:
        pairs, groundings = check(*signature)
        total += pairs
        print(signature, pairs, "term pairs,", groundings, "groundings per pair")
    print(total, "pairs passed. All tests have finite bounds.")
