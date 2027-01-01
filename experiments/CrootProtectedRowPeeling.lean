import CrootProtectedTrimBudget
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Overlapping low-mass rows may be removed as a single union, charging
each site at most once. All retained-neighbor guards are checked against
the entire union, not merely each current row. -/
theorem croot_union_row_mass_bound (I:Finset ℕ) (R:ℕ→Finset ℕ) (b:ℕ→ℚ)
    (hb:∀ i∈I,(∑ n∈R i,(1:ℚ)/n)≤b i):
    ∑ n∈I.biUnion R,(1:ℚ)/n≤ ∑ i∈I,b i:=by
  classical
  have hh:(∑ n∈I.biUnion R,(1:ℚ)/n)≤∑ i∈I,∑ n∈R i,(1:ℚ)/n:=by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hi]
      have h:=Finset.sum_union_inter (s₁:=R i) (s₂:=I.biUnion R) (f:=fun n:ℕ=>(1:ℚ)/n)
      have hnon:0≤∑ n∈R i∩I.biUnion R,(1:ℚ)/n:=Finset.sum_nonneg (fun _ _=>by positivity)
      have hle:∑ n∈R i∪I.biUnion R,(1:ℚ)/n≤(∑ n∈R i,(1:ℚ)/n)+∑ n∈I.biUnion R,(1:ℚ)/n:=by linarith
      exact hle.trans (add_le_add_right (ih (fun j hj=>hb j (Finset.mem_insert_of_mem hj))) _)
  exact hh.trans (Finset.sum_le_sum hb)
theorem croot_protected_peel_rows (A I:Finset ℕ) (R:ℕ→Finset ℕ) (a M:ℕ) (b:ℕ→ℚ)
    (hg:gapSafe A a M)
    (hR:∀ i∈I,R i⊆A)
    (ha:a∉I.biUnion R) (hM:M∉I.biUnion R)
    (hprotect:∀ n∈I.biUnion R,a<n∧n<M∧n-1∈A\I.biUnion R∧n+1∈A\I.biUnion R)
    (hb:∀ i∈I,(∑ n∈R i,(1:ℚ)/n)≤b i):
    gapSafe (A\I.biUnion R) a M ∧
    (∑ n∈A,(1:ℚ)/n)-(∑ i∈I,b i)≤∑ n∈A\I.biUnion R,(1:ℚ)/n:=by
  have hD:I.biUnion R⊆A:=by
    intro n hn
    obtain ⟨i,hi,hn⟩:=Finset.mem_biUnion.mp hn
    exact hR i hi hn
  refine ⟨croot_protected_union_deletion A (I.biUnion R) a M hg hD ha hM hprotect,?_⟩
  rw [croot_protected_union_mass A (I.biUnion R) hD]
  linarith [croot_union_row_mass_bound I R b hb]
#print axioms croot_union_row_mass_bound
#print axioms croot_protected_peel_rows
end
end Erdos287
