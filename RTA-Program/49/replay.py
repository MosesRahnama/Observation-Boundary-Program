from collections import deque
from functools import lru_cache
from itertools import product


def reducts(word, rules):
    for i in range(len(word)):
        for left, right in rules:
            if word.startswith(left, i):
                yield word[:i] + right + word[i+len(left):]


def normal(word, rules):
    while True:
        result = next(reducts(word, rules), None)
        if result is None:
            return word
        assert len(result) < len(word)
        word = result


def complete(depth):
    rules = [('AC', 'C'), ('CDD', 'DC')]
    queue = deque(product(rules, repeat=2))
    added = []
    while queue:
        (u, a), (v, b) = queue.popleft()
        for i in range(min(len(u), depth+1)):
            size = min(len(u)-i, len(v))
            if u[i:i+size] != v[:size]:
                continue
            p = u[:i] + b + u[i+size:]
            q = a + v[size:]
            x, y = normal(p, rules), normal(q, rules)
            if x == y:
                continue
            if len(x) < len(y):
                x, y = y, x
            assert len(x) > len(y)
            pair = (x, y)
            for l, r in rules:
                assert x not in l and x not in r
            for old in rules:
                queue.extend([(old, pair), (pair, old)])
            queue.append((pair, pair))
            added.append(i)
            rules.append(pair)
    return rules, added


def shortest(rules, maximum):
    @lru_cache(None)
    def endpoints(w):
        adjacent = list(reducts(w, rules))
        if not adjacent:
            return {w}
        return set.union(*(endpoints(u) for u in adjacent))
    for length in range(maximum+1):
        failures = []
        for w in product('ACD', repeat=length):
            s = ''.join(w)
            if len(endpoints(s)) > 1:
                failures.append(s)
        if failures:
            return length, failures
    return None


if __name__ == '__main__':
    for d in range(33):
        rs, levels = complete(d)
        assert levels == list(range(1, d+1))
        assert rs[2:] == [('A'+'D'*i+'C', 'D'*i+'C') for i in levels]
        if d <= 6:
            assert shortest(rs, d+4) == (d+4, ['A'+'D'*d+'CDD'])
    print('Passed: cutoffs 0 to 32 and shortest failures for 0 to 6.')
