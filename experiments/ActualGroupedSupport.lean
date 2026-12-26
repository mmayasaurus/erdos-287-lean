import HighSupportPartition
import GroupedPathInterpolation
open scoped BigOperators
namespace Erdos287

/-- Product modulus rows are kept whole at each prime, with absent
row coordinates and the inactive coordinate trivial. -/
def highSupportMod (R:Finset ℕ) (k:ℕ→ℕ) : Option ℕ→ℕ
  | none=>1
  | some p=>if p∈R then p^(k p) else 1

def highSupportWeight (M:ℕ) (R:Finset ℕ) (k:ℕ→ℕ) (n:ℕ)
    (i:Option ℕ) : ZMod (highSupportMod R k i) := (Nat.lcmUpto M/n:ℕ)

def highSupportSites (A B:Finset ℕ) (M:ℕ) (R:Finset ℕ) (k:ℕ→ℕ) :
    Option ℕ→Finset ℕ
  | none=>((A\B)∪(B\A))\R.biUnion (fun p=>((A\B)∪(B\A)).filter (fun n=>¬p^(k p)∣Nat.lcmUpto M/n))
  | some p=>((A\B)∪(B\A)).filter (fun n=>¬p^(k p)∣Nat.lcmUpto M/n)

/-- Actual high-test weights vanish outside their own disjoint
carrier. This handles all precision strata of each prime together. -/
theorem high_support_weight_off (A B:Finset ℕ) (M:ℕ) (R:Finset ℕ) (e k:ℕ→ℕ)
    (hR:∀ p∈R,p.Prime ∧ 0<k p ∧ k p≤e p ∧
      (Nat.lcmUpto M).factorization p=e p ∧ M<(p^(e p-k p+1))*(p^(e p-k p+1)))
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M) :
    ∀ i∈insert none (R.image some),∀ n∈highSupportSites A B M R k i,
      ∀ j≠i,highSupportWeight M R k n j=0 := by
  classical
  obtain ⟨_,hd⟩ := high_support_partition A B M R e k hR hA hB
  change (↑(insert none (R.image some)):Set (Option ℕ)).PairwiseDisjoint
    (highSupportSites A B M R k) at hd
  intro i hi n hn j hji
  have hdiff : n∈(A\B)∪(B\A) := by
    cases i with
    | none=> exact (Finset.mem_sdiff.mp hn).1
    | some p=> exact (Finset.mem_filter.mp hn).1
  cases j with
  | none=>
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simp [highSupportMod])
  | some p=>
    by_cases hp:p∈R
    · apply (ZMod.natCast_eq_zero_iff _ _).mpr
      have hj:some p∈insert none (R.image some) := by simp [hp]
      have hnot : n∉highSupportSites A B M R k (some p) :=
        fun h=>Finset.disjoint_left.mp (hd hj hi hji) h hn
      have hdvd : p^(k p)∣Nat.lcmUpto M/n := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hdiff,h⟩)
      simpa [highSupportMod,hp] using hdvd
    · exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simp [highSupportMod,hp])
#print axioms high_support_weight_off
end Erdos287
