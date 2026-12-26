import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- At most one dilation of a positive site equals a specified target. -/
theorem dilation_fiber_card (W:Finset ℕ) (n h:ℕ) (hn:0<n) :
    (W.filter (fun w=>w*n=h)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact Nat.eq_of_mul_eq_mul_right hn ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

/-- Avoid holes and both neighboring sites simultaneously. The
factor three accounts for h itself in addition to h-1 and h+1. -/
theorem dilation_protection (W F S:Finset ℕ)
    (hS:∀ n∈S,0<n) (hW:3*F.card*S.card<W.card) :
    ∃ w∈W,∀ h∈F,∀ n∈S,w*n≠h ∧ w*n+1≠h ∧ w*n≠h+1 := by
  classical
  let bad:=fun h n=>W.filter (fun w=>w*n=h ∨ w*n+1=h ∨ w*n=h+1)
  have hbad:∀ h∈F,∀ n∈S,(bad h n).card≤3 := by
    intro h hh n hn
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
    have he:bad h n=A∪B∪C := by ext w; simp only [bad,A,B,C,Finset.mem_filter,Finset.mem_union]; tauto
    rw [he]
    have h1:=Finset.card_union_le A B
    have h2:=Finset.card_union_le (A∪B) C
    omega
  let U:=F.biUnion (fun h=>S.biUnion (bad h))
  have hU:U.card≤3*F.card*S.card := by
    calc
      _ ≤ ∑ h∈F,(S.biUnion (bad h)).card := Finset.card_biUnion_le
      _ ≤ ∑ h∈F,∑ n∈S,(bad h n).card := Finset.sum_le_sum (fun h hh=>Finset.card_biUnion_le)
      _ ≤ ∑ h∈F,∑ n∈S,3 := Finset.sum_le_sum (fun h hh=>Finset.sum_le_sum (hbad h hh))
      _ = _ := by simp; ring
  have hex:∃ w∈W,w∉U := by
    by_contra! h
    have hc:=Finset.card_le_card (show W⊆U from h)
    omega
  obtain ⟨w,hw,hout⟩:=hex
  refine ⟨w,hw,?_⟩
  intro h hh n hn
  have hn':w∉bad h n:=fun h=>hout (Finset.mem_biUnion.mpr ⟨_,hh,Finset.mem_biUnion.mpr ⟨n,hn,h⟩⟩)
  simpa [bad,hw] using hn'

/-- If there are several stages, a finite family of candidate chains
is safe whenever the total stage-specific incidence budget is less
than the number of chains. No independence assumption is required. -/
theorem dilation_chain_protection {I J:Type*} [DecidableEq I] [DecidableEq J]
    (W:Finset I) (T:Finset J) (F S:J→Finset ℕ)
    (d:I→J→ℕ) (m:J→ℕ) (hS:∀ j∈T,∀ n∈S j,0<n)
    (hm:∀ j∈T,∀ w:ℕ,(W.filter (fun c=>d c j=w)).card≤m j)
    (hW:(∑ j∈T,3*(F j).card*(S j).card*m j)<W.card) :
    ∃ c∈W,∀ j∈T,∀ h∈F j,∀ n∈S j,d c j*n≠h ∧ d c j*n+1≠h ∧ d c j*n≠h+1 := by
  classical
  let bad:=fun j h n=>W.filter (fun c=>d c j*n=h ∨ d c j*n+1=h ∨ d c j*n=h+1)
  have hbad:∀ j∈T,∀ h∈F j,∀ n∈S j,(bad j h n).card≤3*m j := by
    intro j hj h hh n hn
    let A:=W.filter (fun c=>d c j*n=h)
    let B:=W.filter (fun c=>d c j*n+1=h)
    let C:=W.filter (fun c=>d c j*n=h+1)
    have hA:A.card≤m j := by
      by_cases he:A.Nonempty
      · obtain ⟨c,hc⟩:=he
        have hsub:A⊆W.filter (fun c'=>d c' j=d c j) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩
          exact Nat.eq_of_mul_eq_mul_right (hS j hj n hn) ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hc).2.symm)
        exact (Finset.card_le_card hsub).trans (hm j hj _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]; omega
    have hB:B.card≤m j := by
      by_cases he:B.Nonempty
      · obtain ⟨c,hc⟩:=he
        have hsub:B⊆W.filter (fun c'=>d c' j=d c j) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩
          apply Nat.eq_of_mul_eq_mul_right (hS j hj n hn)
          have h1: d x j*n+1=h := (Finset.mem_filter.mp hx).2
          have h2: d c j*n+1=h := (Finset.mem_filter.mp hc).2
          omega
        exact (Finset.card_le_card hsub).trans (hm j hj _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]; omega
    have hC:C.card≤m j := by
      by_cases he:C.Nonempty
      · obtain ⟨c,hc⟩:=he
        have hsub:C⊆W.filter (fun c'=>d c' j=d c j) := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,?_⟩
          exact Nat.eq_of_mul_eq_mul_right (hS j hj n hn) ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hc).2.symm)
        exact (Finset.card_le_card hsub).trans (hm j hj _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]; omega
    have he:bad j h n=A∪B∪C := by ext c; simp only [bad,A,B,C,Finset.mem_filter,Finset.mem_union]; tauto
    rw [he]
    have h1:=Finset.card_union_le A B
    have h2:=Finset.card_union_le (A∪B) C
    omega
  let U:=T.biUnion (fun j=>(F j).biUnion (fun h=>(S j).biUnion (bad j h)))
  have hU:U.card≤∑ j∈T,3*(F j).card*(S j).card*m j := by
    calc
      _ ≤ ∑ j∈T,((F j).biUnion (fun h=>(S j).biUnion (bad j h))).card := Finset.card_biUnion_le
      _ ≤ ∑ j∈T,∑ h∈F j,((S j).biUnion (bad j h)).card := Finset.sum_le_sum (fun j hj=>Finset.card_biUnion_le)
      _ ≤ ∑ j∈T,∑ h∈F j,∑ n∈S j,(bad j h n).card := Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum (fun h hh=>Finset.card_biUnion_le))
      _ ≤ ∑ j∈T,∑ h∈F j,∑ n∈S j,3*m j := Finset.sum_le_sum (fun j hj=>Finset.sum_le_sum (fun h hh=>Finset.sum_le_sum (hbad j hj h hh)))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        simp
        ring
  have hex:∃ c∈W,c∉U := by
    by_contra! h
    have hc:=Finset.card_le_card (show W⊆U from h)
    omega
  obtain ⟨c,hc,hout⟩:=hex
  refine ⟨c,hc,?_⟩
  intro j hj h hh n hn
  have hn':c∉bad j h n:=fun he=>hout (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_biUnion.mpr ⟨h,hh,Finset.mem_biUnion.mpr ⟨n,hn,he⟩⟩⟩)
  simpa [bad,hc] using hn'
#print axioms dilation_fiber_card
#print axioms dilation_protection
#print axioms dilation_chain_protection
end Erdos287
