import CompactPengWeightedTensor
open MeasureTheory Set Filter
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 0

/-- The truncated tensor sum used for the sieve. The index selection
is arbitrary and the individual Fourier transforms need not coincide
across cells. -/
def compactTensorDensity (k:ℕ) (f:Fin k→Fin k→ℝ→ℂ)
    (A:Finset (Fin k→Fin k)) (s:Fin k→ℝ) : ℂ :=
  ∑ j ∈ A, ∏ i, f i (j i) (s i)
def compactFrequencyWeight (k r:ℕ) (s:Fin k→ℝ) : ℝ :=
  ∏ i,(1+|s i|)^r
def compactTensorNorm (k r:ℕ) (f:Fin k→Fin k→ℝ→ℂ)
    (A:Finset (Fin k→Fin k)) (s:Fin k→ℝ) : ℝ :=
  ‖compactTensorDensity k f A s‖*compactFrequencyWeight k r s

theorem compact_weighted_tensor_integral (k r m:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (hk:26≤k)
    (hr:r+2≤m) (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3)) :
    Integrable (compactTensorNorm k r f A) ∧
      (∫ s,compactTensorNorm k r f A s)≤(k:ℝ)^k*(4*(2:ℝ)^(k^3))^k := by
  classical
  let g:Fin k→Fin k→ℝ→ℝ:=fun i j s=>‖f i j s‖*(1+|s|)^r
  have hgi:∀ i j, Integrable (g i j):=fun i j=>
    (compact_weighted_integral (f i j) r m _ (hf i j) (by positivity) hr (h i j)).1
  have hgb:∀ i j, (∫ s,g i j s)≤4*(2:ℝ)^(k^3):=fun i j=>
    (compact_weighted_integral (f i j) r m _ (hf i j) (by positivity) hr (h i j)).2
  have hprod:∀ j:Fin k→Fin k, Integrable (fun s:Fin k→ℝ=>∏ i,g i (j i) (s i)):=
    fun j=>Integrable.fintype_prod (fun i=>hgi i (j i))
  have hs:=integrable_finsetSum A (fun j _=>hprod j)
  have hc:Continuous (compactTensorNorm k r f A):=by
    unfold compactTensorNorm compactTensorDensity compactFrequencyWeight
    have hd:Continuous (fun s:Fin k→ℝ=>∑ j∈A,∏ i, f i (j i) (s i)):=by
      apply continuous_finsetSum
      intro j _
      apply continuous_finsetProd
      intro i _
      exact (hf i (j i)).comp (continuous_apply i)
    exact hd.norm.mul (by fun_prop)
  have hp:∀ s,compactTensorNorm k r f A s≤∑ j∈A,∏ i,g i (j i) (s i):=by
    intro s
    unfold compactTensorNorm compactTensorDensity
    calc
      _≤(∑ j∈A,∏ i,‖f i (j i) (s i)‖)*compactFrequencyWeight k r s:=by
        apply mul_le_mul_of_nonneg_right _ (by unfold compactFrequencyWeight; positivity)
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        exact (norm_prod _ _).le
      _=_:=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        unfold compactFrequencyWeight g
        exact Finset.prod_mul_distrib.symm
  have hi:Integrable (compactTensorNorm k r f A):=by
    apply hs.mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold compactTensorNorm compactFrequencyWeight; positivity)]
    exact hp s
  refine ⟨hi,?_⟩
  calc
    _≤∫ s:Fin k→ℝ,∑ j∈A,∏ i,g i (j i) (s i):=integral_mono hi hs hp
    _=∑ j∈A,∫ s:Fin k→ℝ,∏ i,g i (j i) (s i):=integral_finsetSum _ (fun j _=>hprod j)
    _=∑ j∈A,∏ i:Fin k, ∫ s:ℝ,g i (j i) s:=by
      apply Finset.sum_congr rfl
      intro j _
      exact integral_fintype_prod_volume_eq_prod (fun i s=>g i (j i) s)
    _≤∑ _j∈A,(4*(2:ℝ)^(k^3))^k:=by
      apply Finset.sum_le_sum
      intro j _
      have hv: (∏ i:Fin k,∫ s:ℝ,g i (j i) s)≤∏ _i:Fin k,4*(2:ℝ)^(k^3):=by
        apply Finset.prod_le_prod₀
        · intro i _
          exact integral_nonneg fun _=>by unfold g; positivity
        · intro i _
          exact hgb i (j i)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hv
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show A.card≤k^k by
        simpa using Finset.card_le_univ A)

theorem compact_weighted_pair_integral (k r m:ℕ)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (hk:26≤k)
    (hr:r+2≤m) (hf:∀ i j,Continuous (f i j))
    (h:∀ i j s,(1+|s|)^m*‖f i j s‖≤(2:ℝ)^(k^3)) :
    Integrable (fun z:(Fin k→ℝ)×(Fin k→ℝ)=>compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2) ∧
    (∫ z:(Fin k→ℝ)×(Fin k→ℝ),compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2)≤(2:ℝ)^(k^5) := by
  obtain ⟨hi,hb⟩:=compact_weighted_tensor_integral k r m f A hk hr hf h
  refine ⟨hi.mul_prod hi,?_⟩
  change (∫ z:(Fin k→ℝ)×(Fin k→ℝ),compactTensorNorm k r f A z.1*compactTensorNorm k r f A z.2 ∂(volume.prod volume))≤(2:ℝ)^(k^5)
  rw [integral_prod_mul,←pow_two]
  apply le_trans _ (compact_tensor_budget k hk)
  apply pow_le_pow_left₀ (integral_nonneg fun _=>by unfold compactTensorNorm compactFrequencyWeight; positivity) hb

#print axioms compact_weighted_tensor_integral
#print axioms compact_weighted_pair_integral
end
end Erdos287.CompactPole
