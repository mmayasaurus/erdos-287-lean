import WandyBridge
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000
/-- If the independent Sloan prefix is replayed through X, the two
checked pieces combine into one continuous prefix. No claim that the
prefix hypothesis has already been discharged in this environment. -/
theorem wandy_joined_from_sloan
    (h : intervalExcluded 2 (1053741*2^16970/1000000)) :
    intervalExcluded 2 (5^24*2^16945) :=
  intervalExcluded_join 2 _ _ _ h wandy_interval (Nat.le_succ _)
#print axioms wandy_joined_from_sloan
end Erdos287
