module

public import RefinedFrontier
public import SquareAfterSafePrimes

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem refinedVerified : intervalExcluded (refinedZ+2) refinedU :=
  refinedWindow afterSafeP_prime afterSafeQ_prime

theorem refinedContinuous (prior : intervalExcluded 2 refinedOld) :
    intervalExcluded 2 refinedU := refinedJoin afterSafeP_prime afterSafeQ_prime prior

#print axioms refinedVerified
#print axioms refinedContinuous
end Erdos287
