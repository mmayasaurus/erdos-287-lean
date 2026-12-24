# Dyadic interaction with two-pattern prime rows
PacketDyadicGrid.lean proves three generic arithmetic statements connecting a packet aggregate and binary-weighted numerator to the complement's denominator grid. PacketDyadicFixture.lean proves two concrete results for actual unit-sum lists, not merely abstract bitsets:
* [1595,3350]: the 197-row table forces 2561 absent; successive unique dyadic levels prohibit 2048,3072,2560. Hence a list cannot cross 2560/2561 with gaps at most two.
* [196,587]: crossing 511/512 forces 511 because 512 is uniquely at the highest dyadic level. The 73-row table therefore forces 438,511,584 simultaneously.

All theorems checked with Lean 4.37.1 and only standard axioms. Neither example extends the existing W203 bound. They illustrate propagation between distinct prime rows and exact dyadic levels.

Computational comparisons (not themselves checked by Lean): PacketDyadicPropagation.py checks Boolean-domain propagation with prime-power bitsets, 770 intervals, no incremental conflict versus uncompressed propagation. PacketDyadicOnly.py restricts to modulus a power of 2: 1128 tests, 953 pass, 173 gap failure, 2 new conflicts at [1595,3350] and [1595,3456] compared to both the independent modulo-only and uncompressed gap+mod tests. The former is checked above. PacketDyadicPath.py checks exact gap-path support with packet switches at modulus 2^h, 990 cases, no new conflicts beyond omitted sites. PacketDyadicForced.py checks counterfactual packet choices, 707 cases with 56 new switch restrictions relative to gap-only support; 73-row example verified above. These are controlled relaxations with no endpoint requirements and without removing all singleton prime rows. They show method behavior, not global exclusion.

Replay in pinned project:
```
lake env lean -R . PacketDyadicGrid.lean
lake env lean -R . PacketDyadicFixture.lean
python PacketDyadicPropagation.py 40 601 13
python PacketDyadicOnly.py 100 1601 23
python PacketDyadicPath.py 40 1001 17
python PacketDyadicForced.py
```
