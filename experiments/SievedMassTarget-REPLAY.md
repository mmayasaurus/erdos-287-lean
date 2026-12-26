# Protected full-precision mass interpolation
Lean 4.37.1 staged checking, standard axioms only.

ProtectedPrimeDigitPool, ProtectedSweepState, ProtectedSweepStep and ProtectedSweepCompletion prove actual arbitrary-precision correction using a shared protected reserve, at most one correction per processed layer. BaselineProtectedPool proves this works for every subset of a safe baseline omission set. ProtectedReserveInterpolation and ProtectedBaselineMassTarget prove a discrete crossing argument without assuming monotonicity of the completed masks. Error ≤(J+1)/a, where J=sum(h(p)-1). Preallocation cost for all digits is at most (2J+1)BJ when watched primes ≤B; ProtectedAllDigitReserve and PreallocatedActualDigitPool provide the exact finite construction from explicit capacity hypotheses. SafeEvenBaseline loses at most 3(|H|+|R|) candidate sites to their protected neighborhoods.

SievedMassTarget ties these together: given a passing high mask, sufficient digit reserve budget and an explicit full/half-mass bracket, there exists a gap-valid, endpoint-retaining mask simultaneously integral at every watched prime and whose reciprocal mass is within (J+1)/a of the target. This is an exact finite conditional theorem; not an exact sum-one counterexample. We have not yet discharged the large-scale bracket and capacity uniformly. No claim of a solution or unconditional asymptotic result.

Replay in dependency order against existing checked proof modules.
