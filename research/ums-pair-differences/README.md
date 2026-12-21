# Pair differences in a family with unique multiset sums

Lean verifies the lower bound $|G|\ge n(n-1)$ for a family of $n$ labels with unique multiset sums when the finite abelian ambient group has cyclic Sylow 2-subgroup. At $n=2,3,4$ it gives Genkin’s conjectured bounds $2,6,12$, respectively. The exponential bound for general $n$ remains open. [Genkin, Conjecture 24 and Theorem 16](https://arxiv.org/pdf/2612.19109v1#page=10) · [Frozen target](../../lean/targets/proposition/Target.lean)

If two distinct labels have a sum equal to another pair sum, remove the two distinct labels from the vector of all ones and add the competing pair, allowing either added label to occur twice. The total multiplicity and weighted sum stay fixed. Uniqueness forces the competing pair to be the same multiset. It follows that a repeated nonzero ordered difference arises only from exchanging the two labels, and in that case it has order two.

A finite abelian group with a cyclic Sylow 2-subgroup has at most one nonzero element of order two. Thus at most one reversed pair can have a common difference. Reassign one of its two ordered pairs to zero. This makes the map from all $n(n-1)$ ordered pairs of distinct labels into the group injective. For instance, $(0,1,3)$ in $\mathbb Z/6\mathbb Z$ has unique multiset sums. The ordered differences are $5,3,1,4,3,2$. The repeated difference is the involution $3$, and zero supplies the remaining value.

## Supports of relations at the involution

A balanced signed relation is a vector $z\in\{-1,0,1\}^n$ with coordinate sum zero. When the weighted sum is the nonzero involution, its support determines the vector up to sign. This gives at most one unordered pair of complementary, equally sized subsets of a given support whose sums differ by the involution.

Suppose two such vectors $z,w$ have the same support. Split $z$ into its restrictions $a$ to the coordinates where they agree and $b$ to the coordinates where they differ. Then $z=a+b$ and $w=a-b$. Balance of $z,w$ implies balance of $a,b$. The two weighted sums of $z,w$ both equal the involution, so the weighted sums of $a,b$ are killed by two. If both restrictions are nonzero, the UMS condition rules out zero for either weighted sum, by adding one to every coefficient. Both weighted sums must then equal the involution, which would make the weighted sum of $z$ zero. Thus one restriction vanishes.

For $(0,12,14,17)$ in $\mathbb Z/18\mathbb Z$, the sum is $7$. The following direct replay checks the UMS hypothesis and evaluates all full-support vectors up to sign.

```python
from itertools import combinations, combinations_with_replacement

values = (0, 12, 14, 17)
indices = range(len(values))
target = sum(values) % 18
print([labels for labels in combinations_with_replacement(indices, 4)
       if sum(values[i] for i in labels) % 18 == target])
print([sum(values[i] if i in positive else -values[i] for i in indices) % 18
       for positive in combinations(indices, 2) if 0 in positive])
```

The output is `[(0, 1, 2, 3)]` and `[17, 3, 9]`. Only the split with positive labels $0,3$ gives the involution $9$.

Credit to Genkin's Lemma 5 for the passage from multiplicities to signed coefficients and to the public discussion for motivating the study of order-two differences. The support argument adds a restriction on balanced relations even when no two labels differ by the involution. [Genkin, Lemma 5](https://arxiv.org/html/2612.19109v1#Thmtheorem5) · [Order-two quotient discussion](https://github.com/lean4human/L4H-20261218-024109-3562-CyclicSylowTwoSubgroupUniqueMultisetSumBound/issues/2)

## A family of size five at order 28

The set $(0,1,3,7,15)$ in $\mathbb Z/28\mathbb Z$ has unique multiset sums. For any multiplicity vector of total five the group sum condition is the congruence $k_1+3k_2+7k_3+15k_4\equiv26\pmod{28}$. Lean verifies that this congruence and the total force each coordinate to equal one. The order is the case $n=5$ of Genkin's bound. Genkin recalls the witness on page 9 in the proof of Proposition 20, crediting Fonollosa's Theorem A. Loning also checked it in the public discussion. [Genkin, Proposition 20 and Conjecture 24](https://arxiv.org/pdf/2612.19109v1) · [Fonollosa, Theorem A](https://arxiv.org/pdf/2607.08366v2) · [Earlier replay](https://github.com/lean4human/L4H-20261218-024109-3562-CyclicSylowTwoSubgroupUniqueMultisetSumBound/issues/2#issuecomment-7847359741)

Run `python3 five-point.py` to reproduce the independent finite check. A UMS family has distinct labels, and translating all labels preserves the comparisons since the total multiplicity is fixed. Every candidate therefore has a translate containing zero. The cyclic groups of orders 20 through 27 and the three noncyclic types with cyclic Sylow 2-subgroup are the only possibilities in that range by the finite abelian group classification. The replay exhausts 109,628 candidate sets in those eleven groups, checking the 125 competing multiplicity vectors unless an equality already rules the set out. The cyclic order-28 control finds the displayed witness. The earlier Lean lower bound $n(n-1)$ covers orders below 20. The exclusions from 20 through 27 use the Python replay. The Lean witness establishes attainment at 28.

## Verification

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From here, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean` and then compile `lean --trust=0 -DwarningAsError=true -o PairDifferences.olean PairDifferences.lean` and run `lean --trust=0 -DwarningAsError=true InvolutiveSupport.lean` and `lean --trust=0 -DwarningAsError=true FivePointWitness.lean`. The audited declarations use `propext`, `Classical.choice` and `Quot.sound`. Original research files are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)
