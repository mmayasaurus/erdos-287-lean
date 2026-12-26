import HighPrimeDisjoint
import DisjointRowPartition
open scoped BigOperators
namespace Erdos287

/-- Each active prime-power test has a disjoint support among the
actual differing sites. Add one inactive row for all uncovered sites. -/
theorem high_support_partition (A B:Finset ℕ) (M:ℕ) (R:Finset ℕ) (e k:ℕ→ℕ)
    (hR:∀ p∈R,p.Prime ∧ 0<k p ∧ k p≤e p ∧
      (Nat.lcmUpto M).factorization p=e p ∧ M<(p^(e p-k p+1))*(p^(e p-k p+1)))
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M) :
    let T:=(A\B)∪(B\A)
    let C:=fun p=>T.filter (fun n=>¬p^(k p)∣Nat.lcmUpto M/n)
    let row:Option ℕ→Finset ℕ:=fun i=>match i with
      | none=>T\R.biUnion C
      | some p=>C p
    let U:=insert none (R.image some)
    (U.biUnion row=T) ∧ (↑U:Set (Option ℕ)).PairwiseDisjoint row := by
  classical
  dsimp only
  let T:=(A\B)∪(B\A)
  let C:=fun p=>T.filter (fun n=>¬p^(k p)∣Nat.lcmUpto M/n)
  let row:Option ℕ→Finset ℕ:=fun i=>match i with
    | none=>T\R.biUnion C
    | some p=>C p
  let U:=insert none (R.image some)
  change (U.biUnion row=T) ∧ (↑U:Set (Option ℕ)).PairwiseDisjoint row
  have hT : ∀ n∈T,0<n ∧ n≤M ∧ n∣Nat.lcmUpto M := by
    intro n hn
    have he:0<n ∧ n≤M := (Finset.mem_union.mp hn).elim
      (fun h=>hA n (Finset.mem_sdiff.mp h).1) (fun h=>hB n (Finset.mem_sdiff.mp h).1)
    exact ⟨he.1,he.2,Finset.dvd_lcm (Finset.mem_Icc.mpr he)⟩
  have hd:(↑R:Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq hpq
    obtain ⟨hpp,hkp,hke,hep,hhigh⟩ := hR p hp
    obtain ⟨hqq,hkq,hkqe,heq,hhighq⟩ := hR q hq
    exact high_row_disjoint T (Nat.lcmUpto M) M p q (e p) (e q) (k p) (k q)
      (Nat.lcmUpto_ne_zero M) hpp hqq hpq hep heq hkp hkq hke hkqe hhigh hhighq hT
  constructor
  · ext n
    constructor
    · intro hn
      obtain ⟨i,hi,hn⟩ := Finset.mem_biUnion.mp hn
      cases i with
      | none=>exact (Finset.mem_sdiff.mp hn).1
      | some p=>exact (Finset.mem_filter.mp hn).1
    · intro hn
      by_cases h:n∈R.biUnion C
      · obtain ⟨p,hp,hpn⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨some p,by simp [U,hp],hpn⟩
      · exact Finset.mem_biUnion.mpr ⟨none,by simp [U],Finset.mem_sdiff.mpr ⟨hn,h⟩⟩
  · intro i hi j hj hij
    have hmem : ∀ p:ℕ,some p∈U→p∈R := by
      intro p hp
      simpa [U] using hp
    cases i with
    | none=>
      cases j with
      | none=>exact (hij rfl).elim
      | some q=>
        apply Finset.disjoint_left.mpr
        intro n hn hq
        exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_biUnion.mpr ⟨q,hmem q hj,hq⟩)
    | some p=>
      cases j with
      | none=>
        apply Finset.disjoint_left.mpr
        intro n hp hn
        exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_biUnion.mpr ⟨p,hmem p hi,hp⟩)
      | some q=>exact hd (hmem p hi) (hmem q hj) (fun h=>hij (congrArg some h))
#print axioms high_support_partition
end Erdos287
