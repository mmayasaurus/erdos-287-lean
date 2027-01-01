import XingModFiniteSearch
open scoped BigOperators
namespace Erdos287

/-- The cofactor cap can always be reduced to its actual maximum.
All larger LCM choices merely multiply the cleared numerator
by a unit modulo p. -/
theorem xing_top_grid_rescale (p H K:ℕ) (hp:p.Prime) (hHK:H≤K) (hK:K<p)
    (S:Finset ℕ) (hS:∀ j∈S,0<j∧j≤H):
    p∣∑ j∈S,Nat.lcmUpto K/j ↔ p∣∑ j∈S,Nat.lcmUpto H/j := by
  let C:=Nat.lcmUpto H
  let D:=Nat.lcmUpto K
  let u:=D/C
  have hC:0<C:=Nat.lcmUpto_pos H
  have hCD:C∣D:=Nat.lcmUpto_dvd_lcmUpto hHK
  have heu:u*C=D:=Nat.div_mul_cancel hCD
  have hunit:¬p∣u:=by
    intro hu
    have hd:p∣D:=hu.trans (show u∣D from ⟨C,heu.symm⟩)
    have hv:1≤D.factorization p:=(hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero K)).mp (by simpa using hd)
    change 1≤(Nat.lcmUpto K).factorization p at hv
    rw [Nat.factorization_lcmUpto K hp,Nat.log_of_lt hK] at hv
    omega
  have he:∑ j∈S,D/j=u*(∑ j∈S,C/j):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hc:j∣C:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hS j hj))
    have hd:j∣D:=hc.trans hCD
    apply Nat.eq_of_mul_eq_mul_right (hS j hj).1
    rw [Nat.div_mul_cancel hd,Nat.mul_assoc,Nat.div_mul_cancel hc,heu]
  rw [he]
  exact ⟨fun h=>(hp.dvd_mul.mp h).resolve_left hunit,fun h=>h.trans (dvd_mul_left _ _)⟩

#print axioms xing_top_grid_rescale
end Erdos287
