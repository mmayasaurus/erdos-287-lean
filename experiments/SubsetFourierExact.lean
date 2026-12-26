import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
open AddChar

/-- Standard root-of-unity filter for any cyclic modulus, not just
    prime moduli. -/
theorem cyclic_character_filter (p:ℕ) [NeZero p] (x:ZMod p) :
    (∑ t:ZMod p,ZMod.stdAddChar (t*x))=if x=0 then (p:ℂ) else 0 := by
  classical
  simp_rw [mul_comm _ x]
  split_ifs with h
  · simp [h,ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

/-- The exact product expansion of a subset characteristic sum. -/
theorem subset_character_product (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) (t:ZMod p) :
    (∏ j∈J,(1+ZMod.stdAddChar (t*w j))) =
      ∑ S∈J.powerset,ZMod.stdAddChar (t*(∑ j∈S,w j)) := by
  classical
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.mul_sum]
  clear hS
  induction S using Finset.induction_on with
  | empty=>simp [AddChar.map_zero_eq_one]
  | @insert a S ha ih =>
    simp [Finset.prod_insert ha,Finset.sum_insert ha,AddChar.map_add_eq_mul,ih]

/-- The unnormalized Fourier identity counts exactly how many
    subsets have zero residue. -/
theorem subset_zero_count_fourier (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p) :
    (∑ t:ZMod p,∏ j∈J,(1+ZMod.stdAddChar (t*w j))) =
      (p:ℂ)*(((J.powerset.filter (fun S=>∑ j∈S,w j=0)).card:ℕ):ℂ) := by
  classical
  simp_rw [subset_character_product p J w]
  rw [Finset.sum_comm]
  simp_rw [cyclic_character_filter]
  rw [←Finset.sum_filter]
  simp [mul_comm]

/-- For a zero-sum-free row the only subset counted is the empty set,
    so the unnormalized Fourier product sum equals exactly p. -/
theorem zero_free_character_identity (p:ℕ) [NeZero p]
    (J:Finset ℕ) (w:ℕ→ZMod p)
    (hzero:∀ S⊆J,S.Nonempty→(∑ j∈S,w j)≠0) :
    (∑ t:ZMod p,∏ j∈J,(1+ZMod.stdAddChar (t*w j)))=(p:ℂ) := by
  classical
  rw [subset_zero_count_fourier]
  have he : J.powerset.filter (fun S=>∑ j∈S,w j=0)={∅} := by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_singleton]
    constructor
    · rintro ⟨hS,hz⟩
      by_contra h
      exact (hzero S hS (Finset.nonempty_iff_ne_empty.mpr h)) hz
    · rintro rfl
      simp
  simp [he]

#print axioms cyclic_character_filter
#print axioms subset_character_product
#print axioms subset_zero_count_fourier
#print axioms zero_free_character_identity
end Erdos287
