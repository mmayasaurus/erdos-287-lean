import TerminalEntropyPrimeFactor
import RowEntropyProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators
namespace Erdos287

/-- Exact factorization for any specified subset of a disjoint
family of large-prime blocks, provided each block separates
against its entire complement. This retains multiplicities of
cofactor pools with equal size. -/
theorem marker_subset_product
    (P:Finset ℕ) (V:Finset ℕ) (J:ℕ→Finset ℕ) (w:ℕ→ℚ)
    (hsep:∀ p∈P,∀ Q:Finset ℕ,Q⊆P→p∉Q→
      (subsetValues (J p∪(V∪Q.biUnion J)) w).card=
        (subsetValues (J p) w).card*(subsetValues (V∪Q.biUnion J) w).card) :
    (subsetValues (V∪P.biUnion J) w).card=
      (subsetValues V w).card*∏ p∈P,(subsetValues (J p) w).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hsub:P⊆insert p P:=Finset.subset_insert _ _
    have hfac:=hsep p (Finset.mem_insert_self _ _) P hsub hp
    have he:V∪(insert p P).biUnion J=J p∪(V∪P.biUnion J):=by
      rw [Finset.biUnion_insert]
      ext x
      simp only [Finset.mem_union]
      tauto
    rw [he,hfac,ih (fun q hq Q hQ hn=>hsep q (hsub hq) Q (hQ.trans hsub) hn),Finset.prod_insert hp]
    ring

/-- The true inherited lower endpoint of a multiplicatively
rescaled strict terminal band remains at least alpha times the
integer child height, even with floor rounding. -/
theorem inherited_band_child (N m p:ℕ) (α:ℝ)
    (hp:0<p) (ha:0≤α)
    (hlo:α*(N:ℝ)<(p:ℝ)*(m:ℝ))
    (hhi:p*m≤N) :
    α*((N/p:ℕ):ℝ)<(m:ℝ) ∧ m≤N/p := by
  have hpR:(0:ℝ)<p:=by exact_mod_cast hp
  have hdiv:(N/p:ℕ)*p≤N:=Nat.div_mul_le_self _ _
  have hdivR:((N/p:ℕ):ℝ)*(p:ℝ)≤N:=by exact_mod_cast hdiv
  have hle:α*((N/p:ℕ):ℝ)*(p:ℝ)≤α*(N:ℝ):=by
    nlinarith [mul_le_mul_of_nonneg_left hdivR ha]
  refine ⟨?_,(Nat.le_div_iff_mul_le hp).2 (by simpa [Nat.mul_comm] using hhi)⟩
  exact (lt_of_mul_lt_mul_right (by nlinarith : (α*((N/p:ℕ):ℝ))*p < (m:ℝ)*p) hpR.le)

/-- A terminal leaf of fixed height J necessarily loses site 1
once alpha*J≥1. -/
theorem fixed_leaf_missing_one (J:ℕ) (α:ℝ)
    (hα:1≤α*(J:ℝ)) (S:Finset ℕ)
    (hS:∀ n∈S,α*(J:ℝ)<(n:ℝ)) : 1∉S := by
  intro h
  have := hS 1 h
  norm_num at this
  linarith
#print axioms marker_subset_product
#print axioms inherited_band_child
#print axioms fixed_leaf_missing_one
end Erdos287
