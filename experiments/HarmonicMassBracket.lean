import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

theorem full_interval_log_lower (a M:ℕ) (ha:0<a) (hM:a≤M) :
    Real.log ((M+1:ℕ):ℝ) - Real.log (a:ℝ) ≤ ∑ n∈Finset.Icc a M,(n:ℝ)⁻¹ := by
  have haR:(0:ℝ)<a:=by exact_mod_cast ha
  have hM' : a ≤ M+1 := by omega
  have hmon : AntitoneOn (fun x:ℝ=>x⁻¹) (Set.Icc (a:ℝ) ((M+1:ℕ):ℝ)) :=
    inv_antitoneOn_Icc_right haR
  have h:=hmon.integral_le_sum_Ico hM'
  rw [Finset.Ico_add_one_right_eq_Icc] at h
  have hpos: (0:ℝ) ∉ Set.uIcc (a:ℝ) ((M+1:ℕ):ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hM')]
    simp [not_le_of_gt haR]
  rw [integral_inv hpos,Real.log_div (by positivity) haR.ne'] at h
  exact h

theorem full_interval_log_upper (a M:ℕ) (ha:0<a) (hM:a≤M) :
    (∑ n∈Finset.Icc a M,(n:ℝ)⁻¹) ≤ Real.log (M:ℝ)-Real.log (a:ℝ)+(a:ℝ)⁻¹ := by
  have haR:(0:ℝ)<a:=by exact_mod_cast ha
  have hmon : AntitoneOn (fun x:ℝ=>x⁻¹) (Set.Icc (a:ℝ) (M:ℝ)) :=
    inv_antitoneOn_Icc_right haR
  have h:=hmon.sum_le_integral_Ico hM
  have hpos: (0:ℝ) ∉ Set.uIcc (a:ℝ) (M:ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast hM)]
    simp [not_le_of_gt haR]
  have hMR:(0:ℝ)<M:=by exact_mod_cast ha.trans_le hM
  rw [integral_inv hpos,Real.log_div hMR.ne' haR.ne'] at h
  have he : (∑ n ∈ Finset.Icc a M,(n:ℝ)⁻¹) =
       (a:ℝ)⁻¹ + ∑ n∈Finset.Ico a M,((n+1:ℕ):ℝ)⁻¹ := by
    rw [Finset.sum_Ico_add' (fun n:ℕ=>(n:ℝ)⁻¹) a M (c:=1)]
    rw [show Finset.Ico (a+1) (M+1)=(Finset.Icc a M).erase a by ext n; simp]
    linarith [Finset.sum_erase_add (Finset.Icc a M) (fun n:ℕ=>(n:ℝ)⁻¹) (Finset.left_mem_Icc.mpr hM)]
  rw [he]
  linarith
#print axioms full_interval_log_lower
#print axioms full_interval_log_upper
end Erdos287
namespace Erdos287

/-- The alternating baseline with endpoints retained costs at most
half the full reciprocal mass plus a boundary allowance. -/
theorem alternating_baseline_upper (a M:ℕ) (ha:0<a) (hM:a≤M) :
    (∑ n∈(Finset.Icc a M)\((Finset.Icc a M).filter
      (fun n=>n%2=0 ∧ a<n ∧ n<M)),(n:ℝ)⁻¹) ≤
      (∑ n∈Finset.Icc a M,(n:ℝ)⁻¹)/2 + 3/(a:ℝ) := by
  classical
  let I:=Finset.Icc a M
  let O:=I.filter (fun n=>n%2=1 ∧ a<n ∧ n<M)
  let E:=I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)
  let S:=I\E
  have hOE:∀ n∈O,n-1∈E ∨ n-1=a:=by
    intro n hn
    obtain ⟨hnI,hnodd,hna,hnM⟩:=Finset.mem_filter.mp hn
    by_cases h:n-1=a
    · exact Or.inr h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega,by omega,by omega⟩)
  let T:=O.filter (fun n=>n-1∈E)
  have hTE:T.image (fun n=>n-1)⊆E:=by
    intro n hn
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hb).2
  have hinj:Set.InjOn (fun n:ℕ=>n-1) ↑T:=by
    intro n hn m hm he
    have h1:0<n:=by have hn':= (Finset.mem_filter.mp ((Finset.mem_filter.mp (show n∈T from hn)).1)).2;omega
    have h2:0<m:=by have hm':= (Finset.mem_filter.mp ((Finset.mem_filter.mp (show m∈T from hm)).1)).2;omega
    change n-1=m-1 at he
    omega
  have hsumT:(∑ n∈T,(n:ℝ)⁻¹)≤∑ n∈E,(n:ℝ)⁻¹:=by
    calc
      _≤∑ n∈T,((n-1:ℕ):ℝ)⁻¹:=by
        apply Finset.sum_le_sum
        intro n hn
        have hnE: n-1∈E:=(Finset.mem_filter.mp hn).2
        have hp:0<n-1:=ha.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hnE).1).1
        exact inv_anti₀ (by exact_mod_cast hp) (by exact_mod_cast Nat.sub_le n 1)
      _=∑ n∈T.image (fun n:ℕ=>n-1),(n:ℝ)⁻¹:=by rw [Finset.sum_image hinj]
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n:ℕ=>(n:ℝ)⁻¹) hTE (fun n hn _=>by positivity)
  have hrem:S\T⊆{a,a+1,M}:=by
    intro n hn
    obtain ⟨hnS,hnT⟩:=Finset.mem_sdiff.mp hn
    obtain ⟨hnI,hnE⟩:=Finset.mem_sdiff.mp hnS
    have hmem:=Finset.mem_Icc.mp hnI
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases he:n=a
    · exact Or.inl he
    by_cases hm:n=M
    · exact Or.inr (Or.inr hm)
    have hnO:n∈O:=by
      refine Finset.mem_filter.mpr ⟨hnI,?_,by omega,by omega⟩
      by_contra! hh
      exact hnE (Finset.mem_filter.mpr ⟨hnI,by omega,by omega,by omega⟩)
    rcases hOE n hnO with hh|hh
    · exact False.elim (hnT (Finset.mem_filter.mpr ⟨hnO,hh⟩))
    · exact Or.inr (Or.inl (by omega))
  have hTS:T⊆S:=by
    intro n hn
    have hnO:= (Finset.mem_filter.mp hn).1
    obtain ⟨hnI,hnodd,_,_⟩:=Finset.mem_filter.mp hnO
    exact Finset.mem_sdiff.mpr ⟨hnI,fun hh=>by have h: n%2=0:=(Finset.mem_filter.mp hh).2.1;omega⟩
  have hcard:(S\T).card≤3:=(Finset.card_le_card hrem).trans (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1))
  have hsumR:(∑ n∈S\T,(n:ℝ)⁻¹)≤3/(a:ℝ):=by
    calc
      _≤∑ n∈S\T,(a:ℝ)⁻¹:=by
        apply Finset.sum_le_sum
        intro n hn
        have hnI:= (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1
        exact inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp hnI).1)
      _=((S\T).card:ℝ)/(a:ℝ):=by simp [div_eq_mul_inv]
      _≤_:=div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hS:=Finset.sum_sdiff (f:=fun n:ℕ=>(n:ℝ)⁻¹) hTS
  have hI:=Finset.sum_sdiff (f:=fun n:ℕ=>(n:ℝ)⁻¹) (Finset.filter_subset (fun n=>n%2=0 ∧ a<n ∧ n<M) I)
  change (∑ n∈S,(n:ℝ)⁻¹)≤(∑ n∈I,(n:ℝ)⁻¹)/2+3/(a:ℝ)
  change (∑ n∈S,(n:ℝ)⁻¹)+(∑ n∈E,(n:ℝ)⁻¹)=∑ n∈I,(n:ℝ)⁻¹ at hI
  have hnon:0≤3/(a:ℝ):=by positivity
  linarith [hS,hI,hsumT,hsumR]
#print axioms alternating_baseline_upper
end Erdos287
