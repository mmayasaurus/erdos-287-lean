W233: exact-root sampler seed 28723303; p=287305591, e=389, c=6, witness=2.
Lean 4.37.1 validates the complete theorem (not a conditional link).
root_sieve_exact.py corrects the lower integer-root bound and samples odd candidates uniformly.
30,000 small exact interval comparisons passed; this search-only change does not affect prior proofs.
MatrixOrderMinus.lean separately proves a classical finite-group order criterion that can certify candidates with a large factored part of n+1. Its concrete modular matrix certificate checks with standard axioms, but an efficient large-integer matrix evaluator and a new frontier example remain future work. No claim of novelty or full resolution.
