import WeightedEnergyDecay
import BaseWitnessEnergyBridge
open scoped BigOperators
namespace Erdos287
open AddChar

noncomputable def tiltedFrequency (p:ℕ) [NeZero p] (J:Finset ℕ) (w:ℕ→ZMod p)
    (u:ℕ→ℝ) (r t:ZMod p):ℂ :=
  ZMod.stdAddChar (-(t*r))*∏ j∈J,((u j:ℂ)*ZMod.stdAddChar (t*w j)+(1-(u j:ℂ)))

theorem tilted_frequency_bound (p:ℕ) [NeZero p] (J:Finset ℕ) (w:ℕ→ZMod p)
    (u:ℕ→ℝ) (r t:ZMod p) (hu:∀ j∈J,0≤u j∧u j≤1) :
    ‖tiltedFrequency p J w u r t‖ ≤
    Real.exp (-4*∑ j∈J,u j*(1-u j)*(((t*w j).valMinAbs:ℝ)/p)^2) := by
  have hz:‖ZMod.stdAddChar (-(t*r))‖=1:=by
    rw [←ZMod.coe_valMinAbs (-(t*r)),ZMod.stdAddChar_coe,Complex.norm_exp]
    simp [Complex.mul_re,Complex.div_re,Complex.normSq_natCast]
  unfold tiltedFrequency
  rw [norm_mul,hz,one_mul,norm_prod]
  calc
    _ ≤ ∏ j∈J,Real.exp (-4*u j*(1-u j)*(((t*w j).valMinAbs:ℝ)/p)^2):=
      Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j hj=>weighted_character_decay p (t*w j) (u j) (hu j hj).1 (hu j hj).2)
    _ = _ := by
      rw [←Real.exp_sum,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem tilted_lcm_minor_target (p:ℕ) [NeZero p] (J B:Finset ℕ)
    (C:ZMod p→ℕ→Finset ℕ) (l r:ZMod p→ℕ) (K:ℕ)
    (w:ℕ→ZMod p) (u:ℕ→ℝ) (target:ZMod p) (Major:Finset (ZMod p))
    (c δ E:ℝ) (hK:0<K) (hc:0≤c) (hδ:0≤δ)
    (hu:∀ j∈J,0≤u j∧u j≤1∧δ≤u j*(1-u j))
    (hC:∀ t∉Major,∀ n∈B,(C t n).Nonempty)
    (hsub:∀ t∉Major,∀ n∈B,C t n⊆J)
    (hb:∀ t∉Major,∀ n∈B,∀ d∈C t n,n∣d)
    (hw:∀ t∉Major,∀ n∈B,r t-l t<n)
    (hQ:∀ t∉Major,∀ n∈B,p∣(C t n).lcm id)
    (hno:∀ t∉Major,∀ v,l t≤v→v≤r t→¬p∣v)
    (hmul:∀ t∉Major,∀ d∈J,(B.filter (fun n=>d∈C t n)).card≤K)
    (henergy:∀ t∉Major,∀ d∈J,(∀ v∈Finset.Icc (l t) (r t),¬d∣v)→c≤(((t*w d).valMinAbs:ℝ)/p)^2)
    (hE:E≤δ*((B.card:ℝ)*c/K))
    (hmajor:((Finset.univ\Major).card:ℝ)*Real.exp (-4*E) <
      (∑ t∈Major,tiltedFrequency p J w u target t).re):
    ∃ S⊆J,∑ j∈S,w j=target := by
  apply weighted_major_minor_target p J w (fun j=>1-(u j:ℂ)) (fun j=>(u j:ℂ)) target Major
    (((Finset.univ\Major).card:ℝ)*Real.exp (-4*E)) hmajor
  change ∑ t∈Finset.univ\Major,‖tiltedFrequency p J w u target t‖≤_
  calc
    _≤∑ t∈Finset.univ\Major,Real.exp (-4*E):=by
      apply Finset.sum_le_sum
      intro t ht
      have htm: t∉Major:=(Finset.mem_sdiff.mp ht).2
      have hgood:=base_witness_energy_bridge B J (C t) p (l t) (r t) K
        (fun d=>((t*w d).valMinAbs:ℝ)/p) c hK hc (hC t htm) (hsub t htm) (hb t htm)
        (hw t htm) (hQ t htm) (hno t htm) (hmul t htm) (henergy t htm)
      have hwgt: E≤∑ j∈J,u j*(1-u j)*(((t*w j).valMinAbs:ℝ)/p)^2:=by
        apply hE.trans
        apply (mul_le_mul_of_nonneg_left hgood hδ).trans
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_right (hu j hj).2.2 (sq_nonneg _))
      exact (tilted_frequency_bound p J w u target t (fun j hj=>⟨(hu j hj).1,(hu j hj).2.1⟩)).trans
        (Real.exp_le_exp.mpr (by linarith))
    _=_:=by simp
#print axioms tilted_frequency_bound
#print axioms tilted_lcm_minor_target
end Erdos287
