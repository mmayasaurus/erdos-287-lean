# Actual high-row path partition bridge
Lean 4.37.1 staged checks, using the existing verified dependency chain:
PartitionPathTransfer, DisjointRowPartition, PeeledRowPartition, GroupedPathInterpolation,
ImageRowPartition, ActualPeeledRowPartition, ActualRowClassBudget, HighSupportPartition,
ActualGroupedSupport, ActualHighPathTransfer, ExceptionalContactCount.
All report only propext, Classical.choice and Quot.sound.
The actual high test has disjoint supports for distinct primes when the active carrier exceeds sqrt(M); each prime's precision is kept whole. Off-row cleared weights vanish. Row-local neutral partitions induce a gap-safe globally passing path, with an explicit interpolation error if the mixed-core and pure-block budgets hold. At sufficiently large scales a tall ordinary prime row has a partition of this form using pure zero-sum peeling and primitive-block bounds. This is not yet the uniform simultaneous classification of every row and does not force exact equality. The companion contact-count lemma formalizes a deterministic relaxation for investigating Peng/Chen-style adjacent forced omissions: more than twice the per-side incidence budget times the number of exceptional labels guarantees a nonexceptional contact. It does not establish the analytical supply of contacts.
