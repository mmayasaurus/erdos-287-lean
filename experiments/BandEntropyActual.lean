import SmoothCoreEntropyBound
import FixedLeafPrimeCount
import MarkerEventuallySmall
open Filter
open scoped BigOperators Topology
namespace Erdos287

noncomputable def poolEntropy (S:Finset ℕ):ℝ :=
  Real.log ((subsetValues S (fun i=>(1:ℚ)/i)).card:ℝ)

theorem subset_values_card_pos (S:Finset ℕ) (w:ℕ→ℚ) :
    0<(subsetValues S w).card := by
  apply Finset.card_pos.mpr
  exact ⟨0,Finset.mem_image.mpr ⟨∅,by simp,by simp⟩⟩

theorem pool_entropy_nonneg (S:Finset ℕ):0≤poolEntropy S := by
  apply Real.log_nonneg
  exact_mod_cast (subset_values_card_pos S (fun i=>(1:ℚ)/i))

theorem subset_values_mono (S T:Finset ℕ) (w:ℕ→ℚ) (h:S⊆T):
    subsetValues S w⊆subsetValues T w := by
  intro z hz
  obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨A,Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hA).trans h),rfl⟩

theorem pool_entropy_mono (S T:Finset ℕ) (h:S⊆T):
    poolEntropy S≤poolEntropy T := by
  apply Real.log_le_log (by exact_mod_cast subset_values_card_pos S (fun i=>(1:ℚ)/i))
  exact_mod_cast Finset.card_le_card (subset_values_mono S T _ h)

theorem pool_entropy_le_card (S:Finset ℕ):
    poolEntropy S≤(S.card:ℝ)*Real.log 2 := by
  have h:(subsetValues S (fun i=>(1:ℚ)/i)).card≤2^S.card:=
    Finset.card_image_le.trans (by rw [Finset.card_powerset])
  unfold poolEntropy
  rw [←Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast subset_values_card_pos S (fun i=>(1:ℚ)/i)) (by exact_mod_cast h)

noncomputable def strictBand (α:ℝ) (n:ℕ):Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i=>α*(n:ℝ)<(i:ℝ))

noncomputable def fullEntropy (n:ℕ):ℝ := poolEntropy (Finset.Icc 1 n)
noncomputable def bandDeficit (α:ℝ) (n:ℕ):ℝ :=
  fullEntropy n-poolEntropy (strictBand α n)

theorem band_deficit_nonneg (α:ℝ) (n:ℕ):0≤bandDeficit α n := by
  apply sub_nonneg.mpr
  exact pool_entropy_mono _ _ (Finset.filter_subset _ _)

theorem fixed_leaf_band_deficit (α:ℝ) (J:ℕ) (hJ:0<J) (hα:1≤α*(J:ℝ)):
    Real.log (1+(1:ℝ)/2^(J-1:ℕ))≤bandDeficit α J := by
  classical
  let U:=Finset.Icc 2 J
  have h1:1∉U:=by simp [U]
  have hU:insert 1 U=Finset.Icc 1 J:=by
    ext x; simp only [U,Finset.mem_insert,Finset.mem_Icc]; omega
  have hb:strictBand α J⊆U:=by
    intro i hi
    obtain ⟨hiI,hiα⟩:=Finset.mem_filter.mp hi
    obtain ⟨hi0,hiJ⟩:=Finset.mem_Icc.mp hiI
    have hiR : (1:ℝ) < i :=hα.trans_lt hiα
    have hi2 : 2 ≤ i :=by exact_mod_cast hiR
    exact Finset.mem_Icc.mpr ⟨hi2,hiJ⟩
  have hh:=missing_site_entropy_loss U (fun i=>(1:ℚ)/i) 1 h1 (by intros;positivity) (by norm_num)
  have hcard:U.card=J-1:=by simp [U]
  rw [hU,hcard] at hh
  change _≤poolEntropy (Finset.Icc 1 J)-poolEntropy U at hh
  have hm:=pool_entropy_mono _ _ hb
  unfold bandDeficit fullEntropy
  linarith
#print axioms pool_entropy_nonneg
#print axioms pool_entropy_mono
#print axioms pool_entropy_le_card
#print axioms fixed_leaf_band_deficit
end Erdos287
