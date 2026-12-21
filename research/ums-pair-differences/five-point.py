from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from time import monotonic

def has_ums(group, labels, multiset_indices):
    add = group[1]
    total = add[add[add[add[labels[0]][labels[1]]][labels[2]]][labels[3]]][labels[4]]
    for i, j, k, ell, m in multiset_indices:
        if add[add[add[add[labels[i]][labels[j]]][labels[k]]][labels[ell]]][labels[m]] == total:
            return False
    return True

def group_data(moduli):
    elements = tuple(product(*(range(modulus) for modulus in moduli)))
    index = {v: i for i, v in enumerate(elements)}
    add = tuple(tuple(index[tuple((x + y) % m for x, y, m in zip(a, b, moduli))]
                      for b in elements) for a in elements)
    return elements, add

length = 5
normal = tuple(range(length))
competing = tuple(I for I in combinations_with_replacement(range(length),length) if I != normal)
assert len(competing) == comb(2*length-1,length)-1 == 125
groups = tuple((m,) for m in range(20, 29)) + ((5,5),(3,9),(3,3,3))
started = monotonic()
stop = "all groups resolved"
try:
    for moduli in groups:
        group = group_data(moduli)
        seen = 0
        witness = None
        for candidate in combinations(range(1,prod(moduli)), length-1):
            if monotonic() - started >= 20:
                raise TimeoutError(f"unfinished group {moduli}, tested {seen} subsets")
            seen += 1
            labels = (0, *candidate)
            if has_ums(group, labels, competing):
                witness = tuple(group[0][i] for i in labels)
                break
        if witness is None:
            assert seen == comb(prod(moduli)-1, length-1)
        print(f"factors={moduli} checked={seen} witness={witness}",flush=True)
except TimeoutError as error:
    stop = str(error)
except BaseException:
    stop = "unexpected failure"
    raise
finally:
    print(f"elapsed={monotonic()-started:.6f}s stop={stop}",flush=True)
