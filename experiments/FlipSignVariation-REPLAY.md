# Signed cubic interpolation obstruction
Lean 4.37.1, standard axioms. For positive rational exchange sites x,
the exact flip mass f(x)=1/x−1/(x+1) has a degree-two interpolant at
any three positive roots a,b,c. Its signed error is the cubic
(x−a)(x−b)(x−c) times a strictly positive factor (with fixed sign).
If signed count, first and second moments and exact mass vanish,
no signed cubic can align strictly with all nonzero signed sites.
For a sequence of distinct positive sites whose exchange signs have
at most three changes, roots in the intervening gaps, padded by roots
outside the site interval when fewer than three changes, provide such
alignment. The checked abstract cubic certificate is reusable; automatic
root placement from an arbitrary list of signs is not yet formalized.
The Python experiment compared 66426 pairs with shared moments, including
31966 with at most three sign changes; none had equal exact mass.
This is conditional on shared moments and does not solve #287.
