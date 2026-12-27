import EventuallyMenuLayerSaturation
open scoped BigOperators
namespace Erdos287

/-- Clear a cofactor row by p times the LCM of its cofactors. -/
theorem cofactor_cleared_mass (J A:Finset ℕ) (p C:ℕ)
    (hA:A⊆J) (hp:0<p) (hC:0<C) (hJ:∀ j∈J,0<j ∧ j∣C) :
    (∑ j∈A,(1:ℚ)/(p*j:ℕ))=((∑ j∈A,(C/j:ℕ):ℕ):ℚ)/(p*C:ℕ) := by
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have h:=hJ j (hA hj)
  have he:((C/j:ℕ):ℚ)*(j:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel h.2
  have hj0:(j:ℚ)≠0:=by exact_mod_cast h.1.ne'
  have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne'
  have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
  field_simp
  nlinarith [he]

/-- In a true cofactor row, maximal carriers may be toggled while
keeping the local modular residue provided their complement covers
the needed residues. The full maximal prime-power layer then
persists in an actual pair of reciprocal sums. -/
theorem actual_cofactor_layer_persists (J U:Finset ℕ) (p q e C j:ℕ)
    (hU:U⊆J) (hj:j∈U) (hp:0<p) (hC:0<C) (hq:q.Prime) (hpow:q^e∣C)
    (hJ:∀ l∈J,0<l ∧ l∣C)
    (hv:¬q∣C/j) (hout:∀ l∈J\U,q∣C/l)
    (a:ZMod p) (hcover:∀ r:ZMod p,∃ B⊆J\U,∑ l∈B,(l:ZMod p)⁻¹=r) :
    ∃ A⊆J,∃ B⊆J,(∑ l∈A,(l:ZMod p)⁻¹)=a ∧
      (∑ l∈B,(l:ZMod p)⁻¹)=a ∧
      q^e∣((∑ l∈A,(1:ℚ)/(p*l:ℕ))-(∑ l∈B,(1:ℚ)/(p*l:ℕ))).den := by
  let v:=fun l:ℕ=>((C/l:ℕ):ℤ)
  have hc:q^e∣p*C:=hpow.trans (dvd_mul_left C p)
  obtain ⟨A,hA,B,hB,hAs,hBs,hd⟩:=modular_menu_retains_layer J U p q e (p*C)
    (fun l=>(l:ZMod p)⁻¹) v a j hU hj (Nat.mul_pos hp hC) hq hc
    (by intro h;exact hv (Int.natCast_dvd_natCast.mp h))
    (fun l hl=>Int.natCast_dvd_natCast.mpr (hout l hl)) hcover
  refine ⟨A,hA,B,hB,hAs,hBs,?_⟩
  rw [cofactor_cleared_mass J A p C hA hp hC hJ,cofactor_cleared_mass J B p C hB hp hC hJ,←sub_div]
  simpa only [v,Int.cast_sub,Int.cast_sum,Int.cast_natCast,Nat.cast_sum] using hd

#print axioms cofactor_cleared_mass
#print axioms actual_cofactor_layer_persists
end Erdos287
