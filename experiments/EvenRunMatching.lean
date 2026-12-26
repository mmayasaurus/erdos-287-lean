import AlternatingDifference
import PartialMatchingMass
open scoped BigOperators
namespace Erdos287

/-- Consecutive pairs of an even changed run can be indexed by
    their two sites, choosing whichever is removed as the source. -/
def runRemove (A:Finset ℕ) (n j:ℕ) : ℕ :=
  if n+2*j∈A then n+2*j else n+2*j+1

def runAdd (A:Finset ℕ) (n j:ℕ) : ℕ :=
  if n+2*j∈A then n+2*j+1 else n+2*j

theorem run_pair_adjacent (A:Finset ℕ) (n j:ℕ) :
    adjacentSites (runRemove A n j) (runAdd A n j) := by
  classical
  unfold runRemove runAdd
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem run_pair_distinct (A:Finset ℕ) (n j k:ℕ) (h:runRemove A n j=runRemove A n k) :
    j=k := by
  classical
  unfold runRemove at h
  split_ifs at h <;> omega

theorem run_add_distinct (A:Finset ℕ) (n j k:ℕ) (h:runAdd A n j=runAdd A n k) :
    j=k := by
  classical
  unfold runAdd at h
  split_ifs at h <;> omega

theorem run_pair_actual_members (A B:Finset ℕ) (a b n k:ℕ)
    (hgA:gapSafe A a b) (hgB:gapSafe B a b) (hlo:a≤n) (hhi:n+2*k≤b)
    (hchanged:∀ j<2*k,n+j∈(A\B)∪(B\A)) :
    ∀ j<k,runRemove A n j∈A\B ∧ runAdd A n j∈B\A := by
  classical
  intro j hj
  rcases even_run_opposite_pair A B a b n k hgA hgB hlo hhi hchanged j hj with h|h
  · have he := (Finset.mem_sdiff.mp h.1).1
    simp [runRemove,runAdd,he,h]
  · have he := (Finset.mem_sdiff.mp h.1).2
    simp [runRemove,runAdd,he,h]

/-- Pair-indexed adjacent mass change sums: an even run's full signed
    reciprocal change is at most k/[a(a+1)]. -/
theorem even_run_mass_bound (A:Finset ℕ) (a n k:ℕ) (ha:0<a) (hn:a≤n) :
    |∑ j∈Finset.range k,((1:ℚ)/runAdd A n j-1/runRemove A n j)|≤
      (k:ℚ)/((a:ℚ)*(a+1)) := by
  classical
  calc
    _≤∑ j∈Finset.range k,|(1:ℚ)/runAdd A n j-1/runRemove A n j| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _j∈Finset.range k,1/((a:ℚ)*(a+1)) :=
      Finset.sum_le_sum (by
        intro j hj
        apply adjacent_reciprocal_change a (runRemove A n j) (runAdd A n j) ha
        · unfold runRemove
          split_ifs <;> omega
        · unfold runAdd
          split_ifs <;> omega
        · exact run_pair_adjacent A n j)
    _=_ := by simp [div_eq_mul_inv]

#print axioms run_pair_actual_members
#print axioms run_pair_distinct
#print axioms run_add_distinct
#print axioms even_run_mass_bound
end Erdos287
