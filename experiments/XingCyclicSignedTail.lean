import XingCyclicPhase
open scoped BigOperators
namespace Erdos287

/-- For any cyclic frequency, the real-coefficient Bernoulli product
has the same norm at the negative frequency. -/
theorem xing_cyclic_weighted_neg (Q:ℕ) [NeZero Q] (S:Finset ℕ)
    (u:ℕ→ℝ) (t:ZMod Q):
    ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (-t*((Q/n:ℕ):ZMod Q)))‖=
    ‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖ := by
  rw [norm_prod,norm_prod]
  apply Finset.prod_congr rfl
  intro n hn
  let r:=t*((Q/n:ℕ):ZMod Q)
  have he:(-t)*((Q/n:ℕ):ZMod Q)=-r:=by simp [r]
  rw [he]
  have hr:ZMod.stdAddChar (-r)=star (ZMod.stdAddChar r):=by
    rw [←ZMod.coe_valMinAbs r,←Int.cast_neg,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    change _ = (starRingEnd ℂ) (Complex.exp _)
    rw [←Complex.exp_conj]
    congr 1
    simp only [Int.cast_neg,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast,map_natCast]
    ring
  rw [hr]
  have h:star ((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar r)=
    (1-(u n:ℂ))+(u n:ℂ)*star (ZMod.stdAddChar r):=by simp [map_add,map_sub,map_mul]
  rw [←h]
  exact norm_star _

#print axioms xing_cyclic_weighted_neg
end Erdos287
