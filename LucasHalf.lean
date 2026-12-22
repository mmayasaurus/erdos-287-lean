module

public import ReplayCore

@[expose] public section

namespace Erdos287

/-- Certifying that the half power is minus one also certifies the full power.
This saves one modular exponentiation per Lucas witness. -/
theorem lucasChecks_of_half (q p a f : Nat)
    (hp : 2 < p) (even : 2 ∣ p-1) (bound : p-1 < 2^f)
    (half : powModFuel a p f ((p-1)/2) = p-1)
    (other : powModFuel a p f ((p-1)/q) ≠ 1) :
    lucasChecks q p a f := by
  have hhalf : (p-1)/2 < 2^f :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
  have odd := Nat.mod_eq_zero_of_dvd even
  have hdouble : (p-1)/2 + (p-1)/2 = p-1 := by omega
  have hsq : ((p-1)*(p-1)) % p = 1 := by
    obtain ⟨k,rfl⟩ : ∃ k, p = k+2 := ⟨p-2, by omega⟩
    have hk : (k+2-1)*(k+2-1) = k*(k+2)+1 := by
      simp only [show k+2-1 = k+1 by omega]
      simp [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm, Nat.mul_two]
    rw [hk, Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨bound, ?_, by rw [half]; omega, other⟩
  have hres : a ^ ((p-1)/2) % p = p-1 := (powModFuel_correct _ _ _ _ hhalf).symm.trans half
  rw [powModFuel_correct _ _ _ _ bound, ← hdouble, Nat.pow_add]
  calc
    _ = (a ^ ((p-1)/2) % p * (a ^ ((p-1)/2) % p)) % p := Nat.mul_mod _ _ _
    _ = 1 := by rw [hres]; exact hsq

#print axioms lucasChecks_of_half
end Erdos287
