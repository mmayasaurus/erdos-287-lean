# Search following W109

Three exact candidate generators (probable-prime screening, not mathematical
certification): independently random shared coefficients, primorial
wheel with consecutive cofactor indices, and primorial hub prime with
many possible adjacent cofactors. For P=t*2^m+1 and Q=tq*2^m+1,
t*a=tq*b and |a-b|=1 imply |aP-bQ|=1. Each actual hit must be
checked using exact Proth witnesses and full LCM/harmonic budgets in Lean.

The first two generators record completed batch seeds; resume versions
accept a comma-separated skip list, and the hub generator also accepts
one. Python random seeds fixed. Interrupted partial batches must be
restarted. Package gmpy2 plus sympy provide the sieve and screening.
All logs are diagnostic and not proofs.
