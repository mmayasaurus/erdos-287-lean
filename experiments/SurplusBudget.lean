import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- For a finite set of marginal costs, the t smallest costs minimize
the mass contribution among all allocations of t extra terms.
The low set is specified by its ordering, so no sorting is trusted. -/
theorem sorted_marginal_min {I : Type*} [DecidableEq I]
    (c : I→ℚ) (low choice : Finset I)
    (hcard : low.card=choice.card)
    (hle : ∀ i∈low,∀ j∈choice\low,c i≤c j) :
    (∑ i∈low,c i)≤∑ i∈choice,c i := by
  classical
  have h1 : (low\choice).card=(choice\low).card := by
    rw [Finset.card_sdiff,Finset.card_sdiff,Finset.inter_comm choice low,hcard]
  by_cases hem : (low\choice).Nonempty
  · obtain ⟨i,hi,him⟩ := Finset.exists_max_image (low\choice) c hem
    have hu : ∑ j∈low\choice,c j≤((low\choice).card:ℚ)*c i := by
      calc
        ∑ j∈low\choice,c j≤∑ _j∈low\choice,c i := Finset.sum_le_sum him
        _=_ := by simp
    have hd : ((choice\low).card:ℚ)*c i≤∑ j∈choice\low,c j := by
      calc
        _=∑ _j∈choice\low,c i := by simp
        _≤_ := Finset.sum_le_sum (fun j hj=>hle i (Finset.mem_sdiff.mp hi).1 j hj)
    rw [h1] at hu
    have hs : (∑ i∈low\choice,c i)≤∑ j∈choice\low,c j := hu.trans hd
    have ha := Finset.sum_sdiff (f:=c) (Finset.inter_subset_left : low∩choice⊆low)
    have hb := Finset.sum_sdiff (f:=c) (Finset.inter_subset_right : low∩choice⊆choice)
    have ea : low\(low∩choice)=low\choice := by ext x; simp
    have eb : choice\(low∩choice)=choice\low := by ext x; simp
    rw [ea] at ha
    rw [eb] at hb
    linarith
  · have hzero : low\choice=∅ := Finset.not_nonempty_iff_eq_empty.mp hem
    have hs : low⊆choice := Finset.sdiff_eq_empty_iff_subset.mp hzero
    rw [Finset.eq_of_subset_of_card_le hs hcard.ge]

/-- An obligatory subset consumes its exact cost and cardinality.
The cheapest remaining terms give a certificate forbidding a quota. -/
theorem quota_budget_exclusion {I : Type*} [DecidableEq I]
    (c : I→ℚ) (choice mandatory low : Finset I) (slack : ℚ)
    (hsub : mandatory⊆choice)
    (hcard : low.card=(choice\mandatory).card)
    (hle : ∀ i∈low,∀ j∈(choice\mandatory)\low,c i≤c j)
    (hbudget : ∑ i∈choice,c i≤slack)
    (hstrict : slack<(∑ i∈mandatory,c i)+(∑ i∈low,c i)) : False := by
  have h := sorted_marginal_min c low (choice\mandatory) hcard hle
  have he := Finset.sum_sdiff (f:=c) hsub
  linarith

/-- Strictly increasing marginal costs ensure that a cheapest set
of costs is prefix-closed within every segment, so it can be attained
by actual integer surplus counts. -/
theorem sorted_marginals_prefix {I : Type*} [DecidableEq I]
    (c : I×ℕ→ℚ) (pool low : Finset (I×ℕ))
    (hsub : low⊆pool)
    (hinc : ∀ i j k,j<k→c (i,j)<c (i,k))
    (hle : ∀ x∈low,∀ y∈pool\low,c x≤c y)
    (i:I) (j k:ℕ) (hjk : j<k)
    (hk : (i,k)∈low) (hj : (i,j)∈pool) : (i,j)∈low := by
  by_contra hn
  have h1 := hle (i,k) hk (i,j) (Finset.mem_sdiff.mpr ⟨hj,hn⟩)
  have h2 := hinc i j k hjk
  linarith

#print axioms sorted_marginal_min
#print axioms quota_budget_exclusion
#print axioms sorted_marginals_prefix
end Erdos287
