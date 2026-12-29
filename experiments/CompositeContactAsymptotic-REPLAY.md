# Composite-slope contacts, and the square-root partner-tag limitation

Lean 4.37.1, staged checks against the restored W1213 dependency chain. These are structural partial results, not a solution of Erdős #287.

New modules in replay order: TaggedPartnerPacking, CompositePowerFiber, CompositeFiberPowerSaving, CompositeContactBudget, SplitCompositeContact, CompositeContactAsymptotic. All printed axioms are among propext, Classical.choice, Quot.sound. Run lake env lean on the files in that order with the earlier project modules available.

The capacity estimate counts distinct positive multiples of 2^k up to M. The asymptotic obstruction concerns this project's square-root tag construction, even with variable widths W(p)>=2: there cannot be disjoint nonempty partner pools for every prime in (H/2,H] with H=2^(4fr), M<=2^(4dr), and 3f>2d. It says nothing about other partner constructions or the full conjecture.

The remedy investigated here is a complete composite-modulus power-fiber bound using CRT and the existing cyclic prime-power estimates. For fixed exponent cutoff J and positive k, the root-count bound (2J)^omega(A) has its kth power bounded by ((2J)^k)^((2J)^k)*A. Larger exponents are counted by their small positive bases without modular restrictions. Together with the previous relative counting lemma, this proves eventual_composite_proper_power_fraction: for exponentially large M and multiplier pool T, algebraic conditions stated in the theorem suffice for arbitrarily small relative proper-power contact loss for any slope A <= M. Unlike the older dyadic-only estimate, it does not require a large power of two dividing A. This opens smaller-tag designs, but no new physical partner construction, global matching, starting pattern, or exact sum has been proved here.
