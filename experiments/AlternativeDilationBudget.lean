import DilationProtection
open scoped BigOperators
namespace Erdos287

/-- For an entire interchangeable list, the number of dilations
on which every candidate is blocked is at most three times the
hole count, independent of list length. -/
theorem fully_blocked_dilations (W F S:Finset ℕ)
    (hS:∀ n∈S,0<n) (hne:S.Nonempty) :
    (W.filter (fun w=>∀ n∈S,∃ h∈F,w*n=h ∨ w*n+1=h ∨ w*n=h+1)).card≤3*F.card := by
  classical
  let D:=W.filter (fun w=>∀ n∈S,∃ h∈F,w*n=h ∨ w*n+1=h ∨ w*n=h+1)
  obtain ⟨n,hn⟩:=hne
  -- Even a fixed member of a fully blocked list must be blocked.
  have hex : ∀ w∈D,∃ h∈F,w*n=h ∨ w*n+1=h ∨ w*n=h+1 :=
    fun w hw=>(Finset.mem_filter.mp hw).2 n hn
  let bad:=fun h=>W.filter (fun w=>w*n=h ∨ w*n+1=h ∨ w*n=h+1)
  have hsub:D⊆F.biUnion bad := by
    intro w hw
    obtain ⟨h,hh,hw'⟩:=hex w hw
    exact Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hw'⟩⟩
  have hbad : ∀ h∈F,(bad h).card≤3 := by
    intro h hh
    let A:=W.filter (fun w=>w*n=h)
    let B:=W.filter (fun w=>w*n+1=h)
    let C:=W.filter (fun w=>w*n=h+1)
    have hA:A.card≤1:=dilation_fiber_card W n h (hS n hn)
    have hC:C.card≤1:=dilation_fiber_card W n (h+1) (hS n hn)
    have hB:B.card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      exact Nat.eq_of_mul_eq_mul_right (hS n hn) (by omega)
    have he:bad h=A∪B∪C := by ext w; simp only [bad,A,B,C,Finset.mem_filter,Finset.mem_union]; tauto
    rw [he]
    have h1:=Finset.card_union_le A B
    have h2:=Finset.card_union_le (A∪B) C
    omega
  calc
    _ ≤ (F.biUnion bad).card:=Finset.card_le_card hsub
    _ ≤ ∑ h∈F,(bad h).card:=Finset.card_biUnion_le
    _ ≤ ∑ h∈F,3:=Finset.sum_le_sum hbad
    _ = _ := by simp [Nat.mul_comm]

/-- Protect at least one site from each interchangeable list,
rather than every site. Mandatory sites are singleton lists. -/
theorem alternative_dilation_protection {I:Type*} [DecidableEq I]
    (W F:Finset ℕ) (R:Finset I) (S:I→Finset ℕ)
    (hS:∀ i∈R,∀ n∈S i,0<n)
    (hne:∀ i∈R,(S i).Nonempty)
    (hW:3*F.card*R.card<W.card) :
    ∃ w∈W,∀ i∈R,∃ n∈S i,∀ h∈F,w*n≠h ∧ w*n+1≠h ∧ w*n≠h+1 := by
  classical
  let D:=fun i=>W.filter (fun w=>∀ n∈S i,∃ h∈F,w*n=h ∨ w*n+1=h ∨ w*n=h+1)
  have hD : (R.biUnion D).card≤3*F.card*R.card := by
    calc
      _ ≤ ∑ i∈R,(D i).card:=Finset.card_biUnion_le
      _ ≤ ∑ i∈R,3*F.card:=Finset.sum_le_sum (fun i hi=>fully_blocked_dilations W F (S i) (hS i hi) (hne i hi))
      _ = _ := by simp; ring
  have hex:∃ w∈W,w∉R.biUnion D := by
    by_contra! h
    have hc:=Finset.card_le_card (show W⊆R.biUnion D from h)
    omega
  obtain ⟨w,hw,hnot⟩:=hex
  refine ⟨w,hw,?_⟩
  intro i hi
  by_contra! h
  have hh:w∈D i:=Finset.mem_filter.mpr ⟨hw,by
    intro n hn
    obtain ⟨z,hz,himpl⟩:=h n hn
    refine ⟨z,hz,?_⟩
    by_cases h1:w*n=z
    · exact Or.inl h1
    · by_cases h2:w*n+1=z
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (himpl h1 h2))⟩
  exact hnot (Finset.mem_biUnion.mpr ⟨i,hi,hh⟩)
#print axioms fully_blocked_dilations
#print axioms alternative_dilation_protection
end Erdos287
