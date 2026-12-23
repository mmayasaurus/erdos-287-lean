module
public import CofactorPairReduction
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Erdos287
open scoped BigOperators

/-- A positive weighted sum over any finite menu of cofactor/prime pairs
    necessarily contains an actual adjacent hit. No assumption on independence. -/
theorem menu_hit_excludes (M : Nat) (xs : List Nat) (S : Finset (Nat×Nat×Nat×Nat))
    (hmax : ∀ d∈xs,d≤M) (hm : M∈xs) (hc : Counterexample xs)
    (hmenu : ∀ z∈S, let (a,b,p,q) := z
      eligiblePrime M p ∧ eligiblePrime M q ∧ b*q≤M ∧
      0<a*p/500 ∧ M≤1358*(a*p/500))
    (hpositive : 0 < (∑ z∈S, if z.1*z.2.2.1+1=z.2.1*z.2.2.2 then (1:Nat) else 0)) : False := by
  have hzero : ∑ z∈S, (if z.1*z.2.2.1+1=z.2.1*z.2.2.2 then (1:Nat) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    rcases z with ⟨a,b,p,q⟩
    have h := hmenu (a,b,p,q) hz
    simp only at h
    obtain ⟨hp,hq,hhi,hB,hlo⟩ := h
    have hno := no_eligible_cross_relation M xs hmax hm hc a b p q hp hq hhi hB hlo
    simp [hno]
  omega

/-- A positive count of matched pairs cannot be recovered from positive
    marginal counts alone. Formal counterexample, arbitrary menu size. -/
theorem disjoint_positive_marginal_model (n : Nat) (_hn : 0<n) :
    ∃ A B : Finset Nat, A.card=n ∧ B.card=n ∧ Disjoint A B ∧
      A∪B=Finset.range (2*n) := by
  let A := Finset.range n
  let B := Finset.Ico n (2*n)
  refine ⟨A,B,by simp [A],?_,?_,?_⟩
  · simp [B]; omega
  · apply Finset.disjoint_left.mpr
    intro d ha hb
    have h := Finset.mem_range.mp ha
    have h' := Finset.mem_Ico.mp hb
    omega
  · ext d
    simp [A,B]
    omega

#print axioms menu_hit_excludes
#print axioms disjoint_positive_marginal_model
end Erdos287
