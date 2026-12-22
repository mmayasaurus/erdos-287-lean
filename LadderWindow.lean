module

public import PowerLadderPair

@[expose] public section

namespace Erdos287
theorem interval_power_ladder (q j a B f bit : Nat)
    (hq : 137 < q) (hp : 3 < bridgeP q j)
    (hB : 2 ≤ B) (hsmall : q < B*B)
    (hcert : Nat.gcd (trialProduct q (List.range' 2 (B-2))) q = 1)
    (hbound : bridgeP q j - 1 < 2^f)
    (hbit : q < 2^bit) (hcheck : ladderCheck q j a bit = true)
    (huQ : bridgeEnd q j < 6 * bridgeH q j)
    (huP : bridgeEnd q j < 3 * bridgeP q j)
    (hb : 0 < (bridgeP q j-1)/64)
    (huB : bridgeEnd q j ≤ 173*((bridgeP q j-1)/64)) :
    intervalExcluded (bridgeP q j) (bridgeEnd q j) := by
  have hs := ladderCheck_sound q j a bit f (by omega) hbit hbound hcheck
  exact interval_power q j a B f hq hp hB hsmall hcert hbound
    hs.1 hs.2.1 hs.2.2 huQ huP hb huB

#print axioms interval_power_ladder
end Erdos287
