"""Finite checks for the four-rule systems in Theorem 6."""
from itertools import product


def rules(p):
    return (("h" + "a" * p, "b" * (p + 1) + "h"),
            ("bhE", "kaE"), ("bk", "ka"), ("Lk", "Lh"))


def reductions(w, rs):
    for lhs, rhs in rs:
        i = w.find(lhs)
        while i >= 0:
            yield w[:i] + rhs + w[i + len(lhs):]
            i = w.find(lhs, i + 1)


def all_words(p, bound):
    rs = rules(p)
    seen = {}
    visiting = set()

    def height(w):
        if w in seen:
            return seen[w]
        assert w not in visiting, w
        visiting.add(w)
        n = 0
        for v in reductions(w, rs):
            assert v.count("h") + v.count("k") == w.count("h") + w.count("k")
            assert "".join(i for i in v if i in "LE") == "".join(i for i in w if i in "LE")
            n = max(n, 1 + height(v))
        visiting.remove(w)
        seen[w] = n
        return n

    maximum = []
    count = 0
    for n in range(bound + 1):
        top = 0
        for letters in product("LEhkab", repeat=n):
            w = "".join(letters)
            h = height(w)
            count += 1
            top = max(top, h)
        maximum.append(top)
    print("p", p, "input words", count, "longest lengths by input size", maximum)
    return count


def rounds(p):
    rs = rules(p)
    checks = 0
    for j in range(1, 50):
        w = "Lh" + "a" * (p * j) + "E"
        for _ in range((p + 2) * j + 1):
            w, = reductions(w, rs)
        assert w == "Lh" + "a" * ((p + 1) * j) + "E"
        checks += 1
    assert not list(reductions("LhE", rs))
    return checks


def closed_walk_test():
    # For every cyclic vertex a fixed walk returns to that vertex in j steps.
    checks = 0
    injected = 0
    for dimension, entries, j in ((2, range(3), 2), (3, range(2), 6)):
        states = range(dimension)
        for matrix in product(entries, repeat=dimension**2):
            edges = [[(v, i) for v in states
                      for i in range(matrix[u*dimension + v])] for u in states]

            def walks(u, length):
                if length == 0:
                    yield ()
                else:
                    for v, label in edges[u]:
                        for suffix in walks(v, length - 1):
                            yield ((v, label),) + suffix

            def counts(start, length):
                totals = [int(start == v) for v in states]
                for _ in range(length):
                    nex = [0] * dimension
                    for u in states:
                        for v, _ in edges[u]:
                            nex[v] += totals[u]
                    totals = nex
                return totals

            for p in (2, 3, 4):
                for u in states:
                    small = counts(u, p*j)
                    large = counts(u, (p+1)*j)
                    assert all(a <= b for a, b in zip(small, large))
                    checks += len(small)
            if dimension == 2:
                cycles = {u: next((path for path in walks(u, j)
                                    if path[-1][0] == u), None) for u in states}
                for u in states:
                    images = set()
                    for path in walks(u, 2*j):
                        vertices = [u] + [e[0] for e in path]
                        i = next(k for k, v in enumerate(vertices) if cycles[v])
                        longer = path[:i] + cycles[vertices[i]] + path[i:]
                        later = [u] + [e[0] for e in longer]
                        k = next(b for b, v in enumerate(later) if cycles[v])
                        assert longer[:k] + longer[k+j:] == path
                        assert longer[-1][0] == path[-1][0]
                        assert longer not in images
                        images.add(longer)
                        injected += 1
    return checks, injected


if __name__ == "__main__":
    count = sum(all_words(p, 7) for p in (2, 3, 4))
    assert count == 3 * sum(6**i for i in range(8))
    print(count, "input words passed")
    print(sum(rounds(p) for p in range(2, 10)), "complete rounds passed")
    cells, paths = closed_walk_test()
    print(cells, "entry comparisons and", paths, "path insertions passed")
