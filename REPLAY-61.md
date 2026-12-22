# Window 61: published-prime-chain integration

This is a **finite** Lean exclusion, not the full conjecture. Starting from the
previous continuous Lean theorem, we integrate 44 final rows of Ahraz Arifuddin's
power-pair table and all 20 rows of Ethan Cheung Wang's extension. Their number
theoretic construction builds on Wankang Chen's work. See the pinned sources:

- https://github.com/Foundation-0/math0/blob/321577cd7484938430ff29adcd4f0e1a641c8aea/studies/erdos_317_287/pairs.json (power rows 2683–2726, zero-based)
- https://github.com/Ethan-prog-netizen/erdos-835-287-progress/blob/e85c85bb0b028beef2fc51e3d43ea3c9468c4ccd/erdos287_chain_extension.json

The endpoint (approximately 1.8821080677618324 × 10^1105) is `1358 * floor((4 * 59748713^142) / 500)`.
`HarmonicWide.lean` improves the conservative block bound using the exact finite
harmonic sum over 500 through 1357. `PowerFamilyWide.lean` reuses the existing
prime-power window proof. `ExternalSeeds61.lean` contains recursively checked
prime certificates and sixteen batch files join each concrete window. The
final theorem is `Erdos287.gap_at_least_three_through_61`.

The integration replay restores the previous checked W60 local build checkpoint,
checks pinned toolchain Lean 4.27.0 and Mathlib revision
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, recompiles upstream P287.Main and
foundational modules, then verifies the new files. The headless run skips only
the Mathlib cache download's optional ProofWidgets JavaScript release and uses
direct Lean compilation for the upstream P287 modules. No mathematical source
of Mathlib or P287 is modified. This is a checkpoint-backed replay, not a fresh
full rebuild from scratch. `replay-one.sh` and `.complete-order` describe the
full source replay; `prepare61.sh` documents the checkpoint integration sequence.

The prior numerical frontier belongs to the cited authors; the formal chain
integration and wider elementary block lemma here are not a claim of priority
or a claim that no other formal proof reaches this range.
