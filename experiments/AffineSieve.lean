module
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287

/-- When c is an inverse of A modulo r, the affine candidate
A*z+1 is divisible by r exactly when z is congruent to r-c. -/
theorem affine_sieve (A z c r : ℕ)
    (hr : 1 < r) (hc : c < r) (hinv : (A*c)%r=1) :
    (A*z+1)%r=0 ↔ z%r=(r-c)%r := by
  have hr0 : 0 < r := by omega
  have hmod : A*c ≡ 1 [MOD r] := by
    unfold Nat.ModEq
    rw [hinv, Nat.mod_eq_of_lt hr]
  have hzero : A*(r-c)+1 ≡ 0 [MOD r] := by
    have he : A*(r-c)+A*c=A*r := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hc)]
    have h₁ : A*(r-c)+A*c ≡ 0 [MOD r] := by
      rw [he]
      simp [Nat.ModEq]
    have h₂ : A*(r-c)+A*c ≡ A*(r-c)+1 [MOD r] :=
      (Nat.ModEq.refl _).add hmod
    exact h₂.symm.trans h₁
  constructor
  · intro h
    have h1 : A*z+1 ≡ A*(r-c)+1 [MOD r] := by
      exact h.trans hzero.symm
    have h2 : A*z ≡ A*(r-c) [MOD r] :=
      Nat.ModEq.add_right_cancel' 1 h1
    have h3 := h2.mul_left c
    have h4 : c*A*z ≡ c*A*(r-c) [MOD r] := by simpa [Nat.mul_assoc] using h3
    have h5 : c*A ≡ 1 [MOD r] := by simpa [Nat.mul_comm] using hmod
    have hh := ((h5.mul_right z).symm.trans h4).trans (h5.mul_right (r-c))
    simpa [Nat.ModEq] using hh
  · intro h
    have h' : z ≡ r-c [MOD r] := h
    have h1 := (h'.mul_left A).add_right 1
    exact h1.trans hzero

#print axioms affine_sieve
end Erdos287
