# Balanced sparse exchanges
Equal numbers of added and removed row terms let us bound the difference of the integer weight sums by r times their *spread* rather than their magnitude. Lean proves this for weights in [T,T+E] with rE<p. Clearing changed cofactors by their product gives a sufficient budget r(H^(k-1)-L^(k-1))<p, when k row sites change and all their cofactors lie in [L,H]. This can be much stronger for narrow rows; it still assumes equal row counts and excludes only signed repairs with the stated grid condition.
Replay XingSignedRowBalancedWeight then XingSignedRowBalancedProduct.
