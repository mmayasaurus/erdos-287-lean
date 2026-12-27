import TiltedShellBudget
open scoped BigOperators
namespace Erdos287

/-- On the physical transition band |h|<j/2 the inverse-cofactor
frequency has exactly the expected centered residue. -/
theorem reciprocal_centered_rep (Q j:ℕ) [NeZero Q] (h:ℤ)
    (hj:0<j) (hdiv:j∣Q) (hh:2*|h|<(j:ℤ)):
    ((h:ZMod Q)*(↑(Q/j:ℕ):ZMod Q)).valMinAbs=h*(Q/j:ℕ) := by
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨by rw [Int.cast_mul,Int.cast_natCast],?_⟩
  have hpos:0<Q/j:=Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) hdiv) hj
  have he:((Q/j:ℕ):ℤ)*j=Q:=by exact_mod_cast Nat.div_mul_cancel hdiv
  have hq:0<((Q/j:ℕ):ℤ):=by exact_mod_cast hpos
  have hbl:-(j:ℤ)<h*2:=by have :=neg_le_abs h;omega
  have hbu:h*2<(j:ℤ):=by have :=le_abs_self h;omega
  constructor
  · nlinarith [mul_lt_mul_of_pos_right hbl hq]
  · nlinarith [mul_lt_mul_of_pos_right hbu hq]

theorem reciprocal_actual_shell_energy (Q X Y:ℕ) [NeZero Q] (J:Finset ℕ)
    (u:ℕ→ℝ) (h:ℤ) (δ:ℝ) (hd:0≤δ) (hY:0<Y)
    (hu:∀ j∈J,δ≤u j*(1-u j))
    (hsite:∀ j∈J,X≤j∧j≤Y∧0<j∧j∣Q)
    (hh:2*|h|<(X:ℤ)):
    δ*(J.card:ℝ)*((h:ℝ)/Y)^2 ≤
      ∑ j∈J,u j*(1-u j)*((((h:ZMod Q)*(↑(Q/j:ℕ):ZMod Q)).valMinAbs:ℝ)/Q)^2 := by
  apply reciprocal_shell_energy Q X Y J u h δ hd hY hu hsite
  intro j hj
  obtain ⟨hx,_,hp,hdiv⟩:=hsite j hj
  apply reciprocal_centered_rep Q j h hp hdiv
  exact hh.trans_le (by exact_mod_cast hx)
#print axioms reciprocal_centered_rep
#print axioms reciprocal_actual_shell_energy
end Erdos287
