module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- Nonnegative edge weights give a checkable fractional matching certificate.
Every bad label has its own capacity K p. The sum of capacities
of all exceptional labels must cover the whole edge weight. -/
theorem fractional_exception_survivor (C E : Finset ℕ) (f g w : ℕ → ℕ)
    (K : ℕ → ℕ)
    (hcap : ∀ p ∈ E, ∑ n ∈ C.filter (fun n => f n = p ∨ g n = p), w n ≤ K p)
    (hweight : (∑ p ∈ E, K p) < ∑ n ∈ C, w n) :
    ∃ n ∈ C, f n ∉ E ∧ g n ∉ E := by
  classical
  by_contra hn
  let k : ℕ → ℕ := fun n => if f n ∈ E then f n else g n
  have hk : ∀ n ∈ C, k n ∈ E := by
    intro n h
    by_cases hf : f n ∈ E
    · simp [k,hf]
    · have hg : g n ∈ E := by
        by_contra hh
        exact hn ⟨n,h,hf,hh⟩
      simp [k,hf,hg]
  have hsum : ∑ n ∈ C, w n = ∑ p ∈ E, ∑ n ∈ C.filter (fun n => k n = p), w n := by
    rw [← Finset.sum_fiberwise_of_maps_to hk w]
  have hle : ∑ p ∈ E, ∑ n ∈ C.filter (fun n => k n = p), w n ≤ ∑ p ∈ E, K p := by
    apply Finset.sum_le_sum
    intro p hp
    apply le_trans _ (hcap p hp)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      have h := Finset.mem_filter.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨h.1,?_⟩
      by_cases hf : f n ∈ E
      · exact Or.inl (by simpa [k,hf] using h.2)
      · exact Or.inr (by simpa [k,hf] using h.2)
    · intro i hi hni
      exact Nat.zero_le _
  rw [← hsum] at hle
  exact (not_lt_of_ge hle) hweight

#print axioms fractional_exception_survivor
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- A uniform capacity is the standard fractional matching special case. -/
theorem fractional_matching_survivor (C E : Finset ℕ) (f g w : ℕ → ℕ)
    (K : ℕ)
    (hcap : ∀ p ∈ E, ∑ n ∈ C.filter (fun n => f n = p ∨ g n = p), w n ≤ K)
    (hweight : E.card * K < ∑ n ∈ C, w n) :
    ∃ n ∈ C, f n ∉ E ∧ g n ∉ E := by
  apply fractional_exception_survivor C E f g w (fun _ => K) hcap
  simpa using hweight

/-- A cycle of five candidate prime labels with weight one on
every edge survives any two exceptional labels. A disjoint
matching by itself certifies survival only against one label. -/
theorem five_cycle_fractional (E : Finset ℕ) (hE : E.card ≤ 2)
    (hLabels : E ⊆ Finset.range 5) :
    ∃ n ∈ Finset.range 5, n ∉ E ∧ (n+1)%5 ∉ E := by
  apply fractional_matching_survivor (Finset.range 5) E id (fun n => (n+1)%5) (fun _ => 1) 2
  · intro p hp
    have h := hLabels hp
    have hlt := Finset.mem_range.mp h
    interval_cases p <;> decide
  · norm_num
    omega

#print axioms fractional_matching_survivor
#print axioms five_cycle_fractional
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- The actual five-label cycle found near ten million. Every
edge corresponds to adjacent multiples in the upper half of
the interval; the primality tests are independent of the LP. -/
def primeCycleLabels : List ℕ := [1064801,1197901,1397551,1118041,1277761]
def primeCyclePairs : List (ℕ × ℕ) :=
  [(9583209,9583208),(8385307,8385306),(5590204,5590205),
   (8944328,8944327),(6388805,6388806)]

theorem primeCycle_arithmetic :
    (∀ p ∈ primeCycleLabels, Nat.Prime p) ∧
    (∀ p ∈ primeCycleLabels, 10000000 < p * p ∧ 10000000 / p ≤ 14) ∧
    (∀ i : Fin 5,
       let a := primeCycleLabels[i.val]!
       let b := primeCycleLabels[(i.val+1)%5]!
       let (u,v) := primeCyclePairs[i.val]!
       a ∣ u ∧ b ∣ v ∧ (u+1=v ∨ v+1=u) ∧
       5000000 ≤ u ∧ u ≤ 10000000 ∧ 5000000 ≤ v ∧ v ≤ 10000000) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    simp [primeCycleLabels] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    simp [primeCycleLabels] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide
  · intro i
    fin_cases i <;> decide

#print axioms primeCycle_arithmetic
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- Two exceptional primes cannot meet all five edges, even if
the exceptional set also contains unrelated primes. -/
theorem actual_cycle_survivor (E : Finset ℕ) (hE : E.card ≤ 2) :
    ∃ u v p q : ℕ, p.Prime ∧ q.Prime ∧ p ∉ E ∧ q ∉ E ∧
      p ∣ u ∧ q ∣ v ∧ (u+1=v ∨ v+1=u) ∧
      5000000 ≤ u ∧ u ≤ 10000000 ∧ 5000000 ≤ v ∧ v ≤ 10000000 ∧
      10000000 / p ≤ 14 ∧ 10000000 / q ≤ 14 := by
  let lab : ℕ → ℕ := fun i => primeCycleLabels[i]!
  let F := (Finset.range 5).filter (fun i => lab i ∈ E)
  have hF : F.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn lab
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj h
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      interval_cases i <;> interval_cases j <;> simp_all [lab,primeCycleLabels]
  obtain ⟨i,hi,h1,h2⟩ := five_cycle_fractional F (hF.trans hE)
    (Finset.filter_subset _ _)
  have hi' := Finset.mem_range.mp hi
  have hi'' : (i+1)%5 ∈ Finset.range 5 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hn1 : lab i ∉ E := fun hh => h1 (Finset.mem_filter.mpr ⟨hi,hh⟩)
  have hn2 : lab ((i+1)%5) ∉ E := fun hh => h2 (Finset.mem_filter.mpr ⟨hi'',hh⟩)
  have hpair := primeCycle_arithmetic.2.2 ⟨i,hi'⟩
  have hp : lab i ∈ primeCycleLabels := by
    interval_cases i <;> decide
  have hq : lab ((i+1)%5) ∈ primeCycleLabels := by
    interval_cases i <;> decide
  refine ⟨(primeCyclePairs[i]!).1,(primeCyclePairs[i]!).2,lab i,lab ((i+1)%5),
    primeCycle_arithmetic.1 _ hp,primeCycle_arithmetic.1 _ hq,hn1,hn2,
    ?_,?_,?_,?_,?_,?_,?_,(primeCycle_arithmetic.2.1 _ hp).2,(primeCycle_arithmetic.2.1 _ hq).2⟩
  all_goals
    interval_cases i <;> decide

#print axioms actual_cycle_survivor
end Erdos287
