import FourierEnergyBridge
import ActualCenteredEnergy
open scoped BigOperators
namespace Erdos287
open AddChar

/-- Translate the cyclic character filter to any prescribed target. -/
theorem subset_target_count_fourier (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (r:ZMod p) :
    (∑ t:ZMod p,ZMod.stdAddChar (-(t*r))*∏ j∈J,(1+ZMod.stdAddChar (t*w j))) =
      (p:ℂ)*(((J.powerset.filter (fun S=>∑ j∈S,w j=r)).card:ℕ):ℂ) := by
  classical
  simp_rw [subset_character_product p J w,Finset.mul_sum,←AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  have he:∀ S∈J.powerset,(∑ t:ZMod p,ZMod.stdAddChar (-(t*r)+t*∑ j∈S,w j))=
      if (∑ j∈S,w j)=r then (p:ℂ) else 0 := by
    intro S hS
    have hh:∀ t:ZMod p,-(t*r)+t*∑ j∈S,w j=t*((∑ j∈S,w j)-r):=by intro t; ring
    simp_rw [hh,cyclic_character_filter,sub_eq_zero]
  rw [Finset.sum_congr rfl he,←Finset.sum_filter]
  simp [mul_comm]

/-- Missing even a single prescribed residue forces a large
nontrivial Fourier coefficient. -/
theorem missing_target_large_frequency (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (r:ZMod p) (B:ℝ)
    (hmiss:∀ S⊆J,(∑ j∈S,w j)≠r)
    (hgap:(p-1:ℕ)*B<(2:ℝ)^J.card) :
    ∃ t:ZMod p,t≠0 ∧ B<‖∏ j∈J,(1+ZMod.stdAddChar (t*w j))‖ := by
  classical
  let F:=fun t:ZMod p=>ZMod.stdAddChar (-(t*r))*∏ j∈J,(1+ZMod.stdAddChar (t*w j))
  have hF0:F 0=(2:ℂ)^J.card:=by simp [F,AddChar.map_zero_eq_one,Finset.prod_const]; norm_num
  have hzero:(J.powerset.filter (fun S=>∑ j∈S,w j=r))=∅:=by
    ext S; simp only [Finset.mem_filter,Finset.mem_powerset,Finset.notMem_empty,iff_false]
    exact fun h=>hmiss S h.1 h.2
  have htotal:(∑ t:ZMod p,F t)=0:=by rw [subset_target_count_fourier p J w r,hzero]; simp
  have hsplit:=Finset.sum_erase_add (s:=Finset.univ) F (Finset.mem_univ (0:ZMod p))
  rw [htotal,hF0] at hsplit
  by_contra! hbound
  have hnorm:‖∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,F t‖≤(p-1:ℕ)*B:=by
    calc
      _≤∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,‖F t‖:=norm_sum_le _ _
      _≤∑ _t∈(Finset.univ:Finset (ZMod p)).erase 0,B:=by
        apply Finset.sum_le_sum
        intro t ht
        have hu:‖ZMod.stdAddChar (-(t*r))‖=1:=by
          rw [←ZMod.coe_valMinAbs (-(t*r)),ZMod.stdAddChar_coe,Complex.norm_exp]
          simp [Complex.mul_re,Complex.div_re,Complex.normSq_natCast]
        dsimp [F]; rw [norm_mul,hu,one_mul]
        exact hbound t (Finset.ne_of_mem_erase ht)
      _=_:=by simp [Finset.card_erase_of_mem,ZMod.card]
  have htri:‖(2:ℂ)^J.card‖=‖∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,F t‖:=by
    have he:(2:ℂ)^J.card=-(∑ t∈(Finset.univ:Finset (ZMod p)).erase 0,F t):=by linear_combination hsplit
    rw [he,norm_neg]
  simp only [norm_pow,Complex.norm_ofNat] at htri
  linarith

theorem missing_target_low_energy (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (r:ZMod p) (E:ℝ)
    (hmiss:∀ S⊆J,(∑ j∈S,w j)≠r)
    (hgap:(p-1:ℕ)*((2:ℝ)^J.card*Real.exp (-2*E))<(2:ℝ)^J.card) :
    ∃ t:ZMod p,t≠0 ∧ ∑ j∈J,(((t*w j).valMinAbs:ℝ)/p)^2<E := by
  obtain ⟨t,ht,hbig⟩:=missing_target_large_frequency p J w r _ hmiss hgap
  let x:=fun j:ℕ=>((t*w j).valMinAbs:ℝ)/p
  have hprod:‖∏ j∈J,(1+ZMod.stdAddChar (t*w j))‖≤
      (2:ℝ)^J.card*Real.exp (-2*∑ j∈J,(x j)^2):=by
    rw [norm_prod]
    calc
      _≤∏ j∈J,2*|Real.cos (Real.pi*x j)|:=Finset.prod_le_prod₀
        (fun _ _=>norm_nonneg _) (fun j _=>(character_norm_from_rep p (t*w j) (t*w j).valMinAbs (ZMod.coe_valMinAbs _)).le)
      _=(2:ℝ)^J.card*(∏ j∈J,|Real.cos (Real.pi*x j)|):=by rw [Finset.prod_mul_distrib,Finset.prod_const]
      _≤_:=mul_le_mul_of_nonneg_left (finite_cosine_energy_decay J x (fun j _=>centered_ratio_bound p (t*w j))) (by positivity)
  refine ⟨t,ht,?_⟩
  change ∑ j∈J,(x j)^2<E
  by_contra! hn
  have hh:=hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -2*∑ j∈J,(x j)^2≤ -2*E)) (by positivity))
  exact (not_lt_of_ge hh) hbig
#print axioms subset_target_count_fourier
#print axioms missing_target_large_frequency
#print axioms missing_target_low_energy
end Erdos287
