# Counting kernel elements and quotient fibers together

Fix a normal subgroup $N$ of $G$ and an order condition that is preserved
under taking multiples. Count the elements of $N$ whose orders satisfy
the condition. For each nonidentity element of $G/N$ whose order satisfies
it, count the whole fiber of size $|N|$. Every lift has order divisible
by its image order. The fibers are disjoint from the kernel and from each
other. The sum is therefore a lower bound for the number of elements of
$G$ satisfying the condition. Under the frozen divisibility bijection
the sum is also a lower bound for the corresponding number in $S$.

For a small example, take the cyclic group of order four and its
subgroup of order two. For the condition “even order,” the nonidentity
element of the quotient contributes its two lifts, the two generators
of order four. The involution in the kernel contributes one more.
The bound is three and all three elements have even order.

Lean verifies the combined bound in KernelQuotientCounts.lean. The
general simplicity implication still needs a violating order count or
another argument for each possible proper normal subgroup. [Earlier quotient count](https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/2#issuecomment-7803104821) · [Frozen target](https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/blob/6d17955b8d9b97763a5c73c4f21d4454db0cb1fe/lean/targets/proposition/Target.lean)

Compile the frozen Target.lean before checking
KernelQuotientCounts.lean. Lean 4.35.0 passed at trust level zero
with warnings treated as errors. The original additions are shared
under CC BY 4.0.

## Normal-subgroup restriction for degree thirteen

A divisibility bijection to $A_{13}$ preserves the populations of
orders 11 and 13. They contain 283,046,400 and 479,001,600 elements.
The Sylow normalizers in the source group therefore have orders
110 and 78. A normal subgroup containing the corresponding Sylow
subgroup has index dividing 10 or 6 by the Frattini argument,
after cancelling the prime that occurs once in the group order.
If the subgroup misses both primes, the two Sylow-size congruences
exclude every nontrivial order.

Lean checks that every proper nontrivial normal subgroup has
index two. The known written argument covers the full degree-thirteen
case. The index-two exclusion remains to be formalized here.
[Amiri's question](https://arxiv.org/html/1401.0300v51#p1228.1) · [Prior written argument, Theorem 4.5](https://github.com/ai-math-notes/kourovka-21-2/blob/d5ff805d5d29c417ae836a90ce85e5c48d3fb24e/note.md#L341-L347)

- `A13CycleCounts.lean` checks the cycle counts using Mathlib and transfers
  both counts through the divisibility bijection.
- `NormalizerIndex.lean` proves the index restriction with the two normalizer
  orders and the isolated-prime congruences as hypotheses.
- `IsolatedPrimeCongruence.lean` includes chronoai-shining's congruence
  argument and commuting-pair lemma from the degree-seven analysis.
  [Original contribution](https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7838466287)
- `A13Kernel.lean` combines those results with ElonSG's Sylow count proof
  from the degree-eleven and degree-twelve cases.
  [Original contribution](https://github.com/lean4human/L4H-20261217-072657-CF6B-SimplicityFromDivisibilityOfElementOrders/issues/3#issuecomment-7950928940)

Use the pinned Lean 4.35.0 and Mathlib environment with the directory
containing the generated modules on the Lean search path. Compile
`A13CycleCounts`, `NormalizerIndex` and `IsolatedPrimeCongruence` before
checking `A13Kernel`. Use `--trust=0 -DwarningAsError=true` for each step.
