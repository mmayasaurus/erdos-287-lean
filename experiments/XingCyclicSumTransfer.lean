import XingCyclicPhase
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- An explicit finite sum transfer with no implicit filters or scale
parameters in the interface, making the large theorem easier to check. -/
theorem xing_cyclic_sum_transfer (Q:ℕ) [NeZero Q] (S:Finset ℕ)
    (F:Finset (ZMod Q)) (u:ℕ→ℝ)
    (hS:∀ n∈S,0<n∧n∣Q):
    (∑ t∈F,‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*ZMod.stdAddChar (t*((Q/n:ℕ):ZMod Q)))‖)=
    ∑ f∈F.image ZMod.valMinAbs,‖∏ n∈S,((1-(u n:ℂ))+(u n:ℂ)*Complex.exp
      (2*(Real.pi:ℂ)*(((f:ℝ)/n:ℝ):ℂ)*Complex.I))‖ := by
  classical
  symm
  rw [Finset.sum_image (fun a _ b _ hab=>ZMod.injective_valMinAbs hab)]
  symm
  apply Finset.sum_congr rfl
  intro t ht
  apply congrArg norm
  apply Finset.prod_congr rfl
  intro n hn
  obtain ⟨hn0,hnd⟩:=hS n hn
  rw [←xing_cyclic_reciprocal_phase Q n t.valMinAbs hn0 hnd,ZMod.coe_valMinAbs]

#print axioms xing_cyclic_sum_transfer
end Erdos287
