module

public import PowerLadder
public import BridgeCore

@[expose] public section

namespace Erdos287

/-- Compute the neighboring rungs together so that all three Lucas
equalities and inequalities share the same modular exponentiation. -/
def ladderCheck (q j a bit : Nat) : Bool :=
  let m := bridgeP q j
  let x := powerLadder a q m bit j
  let y := powModFuel x m bit q
  (y*y % m == 1) && (y != 1) && (x*x % m != 1)

theorem ladderCheck_sound (q j a bit f : Nat)
    (hq : 0 < q) (hb : q < 2^bit) (hf : bridgeP q j-1 < 2^f)
    (h : ladderCheck q j a bit = true) :
    powModFuel a (bridgeP q j) f (bridgeP q j-1) = 1 ∧
    powModFuel a (bridgeP q j) f ((bridgeP q j-1)/2) ≠ 1 ∧
    powModFuel a (bridgeP q j) f ((bridgeP q j-1)/q) ≠ 1 := by
  let m := bridgeP q j
  let z := 2*q^(j+1)
  have hm : m-1 = z := by simp [m,z,bridgeP,bridgeH]
  have h2 : (m-1)/2 = q^(j+1) := by
    rw [hm]; dsimp [z]; omega
  have hq' : (m-1)/q = 2*q^j := by
    rw [hm]; dsimp [z]; rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_div_cancel _ hq
  have hf2 : (m-1)/2 < 2^f := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hfq : (m-1)/q < 2^f := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hf
  change powModFuel a m f (m-1) = 1 ∧
    powModFuel a m f ((m-1)/2) ≠ 1 ∧ powModFuel a m f ((m-1)/q) ≠ 1
  rw [powModFuel_correct _ _ _ _ hf, powModFuel_correct _ _ _ _ hf2,
    powModFuel_correct _ _ _ _ hfq, h2, hq', hm]
  have hx := powerLadder_squared_correct a q m bit j hb
  have hy := powerLadder_correct a q m bit (j+1) hb
  have hz := powerLadder_squared_correct a q m bit (j+1) hb
  unfold ladderCheck at h
  change ((powerLadder a q m bit (j+1) * powerLadder a q m bit (j+1) % m == 1) &&
    (powerLadder a q m bit (j+1) != 1) &&
    (powerLadder a q m bit j * powerLadder a q m bit j % m != 1)) = true at h
  simp only [Bool.and_eq_true_iff, beq_iff_eq, bne_iff_ne] at h
  rw [Nat.pow_two] at hx hz
  exact ⟨hz ▸ h.1.1, hy ▸ h.1.2, hx ▸ h.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ladder_demo_140256491 : ladderCheck 140256491 126 5 28 = true := by
  decide +kernel

#print axioms ladderCheck_sound
#print axioms ladder_demo_140256491
end Erdos287
