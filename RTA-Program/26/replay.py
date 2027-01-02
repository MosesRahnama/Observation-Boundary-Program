"""Finite checks for two systems, with first-order patterns and explicit positions."""
from itertools import product

a, b, s, t, e, v = [(c,) for c in "abstev"]


def F(*args):
    return ("F", *args)


def G(x, y):
    return ("G", x, y)


pair = [(b, a, 1), (F(a, b, "x"), F("x", "x", "x"), 0)]
five = [(b, a, 4), (F(a, b, "x", s), G("x", "x"), 3),
        (G("x", "y"), F("x", "x", "y", s), 2), (s, t, 1),
        (F("u", "v", "w", t), e, 0)]


def positions(tree, path=()):
    yield path, tree
    if isinstance(tree, tuple):
        for i, child in enumerate(tree[1:], 1):
            yield from positions(child, path+(i,))


def replace(tree, path, sub):
    if not path:
        return sub
    i = path[0]
    return tree[:i] + (replace(tree[i], path[1:], sub),) + tree[i+1:]


def match(pattern, tree, env):
    if isinstance(pattern, str):
        return env.setdefault(pattern, tree) == tree
    return (len(pattern) == len(tree) and pattern[0] == tree[0] and
            all(match(x, y, env) for x, y in zip(pattern[1:], tree[1:])))


def instantiate(pattern, env):
    if isinstance(pattern, str):
        return env[pattern]
    return (pattern[0],) + tuple(instantiate(v, env) for v in pattern[1:])


def all_steps(tree, rules):
    result = {}
    for pos, sub in positions(tree):
        for left, right, rank in rules:
            env = {}
            if match(left, sub, env):
                assert pos not in result
                result[pos] = (left, right, rank,
                               replace(tree, pos, instantiate(right, env)))
    return result


def starts(path, prefix):
    return path[:len(prefix)] == prefix


def residuals(earlier, step, left, right, earlier_left):
    if earlier == step:
        return []
    if starts(earlier, step):
        rest = earlier[len(step):]
        return [step + new + rest[len(old):]
                for old, x in positions(left) if isinstance(x, str) and starts(rest, old)
                for new, y in positions(right) if x == y]
    if starts(step, earlier):
        rest = step[len(earlier):]
        if not any(isinstance(x, str) and starts(rest, old)
                   for old, x in positions(earlier_left)):
            return []
    return [earlier]


def value(tree):
    if tree == b:
        return a
    if tree == s:
        return t
    if tree[0] == "G":
        return e
    if tree[0] == "F":
        children = tuple(map(value, tree[1:]))
        return e if children[-1] == t else F(*children)
    return tree


def exercise(tree, rules):
    old = all_steps(tree, rules)
    for path, (left, right, rank, after) in old.items():
        new = all_steps(after, rules)
        surviving = set()
        for p, (pattern, _, grade, _) in old.items():
            for r in residuals(p, path, left, right, pattern):
                assert r in new and new[r][0] == pattern and new[r][2] <= grade
                surviving.add(r)
        for r in new.keys() - surviving:
            assert new[r][2] < rank
        if rules == five:
            assert value(tree) == value(after)
            assert not all_steps(value(tree), rules)
    return len(old)


def paths(rules, start, ps):
    x = start
    for p in ps:
        x = all_steps(x, rules)[p][-1]
    assert x == start


if __name__ == "__main__":
    paths(pair, F(a, b, b), [(), (1,)])
    paths(five, F(a, b, b, s), [(), (), (1,)])
    for rules, children in [(pair, [a, b, v, F(a, b, b), F(b, b, v)]),
                            (five, [a, b, s, t, e, v, G(b, a),
                                    F(a, b, b, s), F(b, v, b, t)])]:
        arity = 3 if rules == pair else 4
        cases = [F(*xs) for xs in product(children, repeat=arity)]
        if rules == five:
            cases.extend(G(*xs) for xs in product(children, repeat=2))
        print(len(cases), "terms,", sum(exercise(x, rules) for x in cases), "steps")
    print("Both cycles and all finite position checks passed.")
