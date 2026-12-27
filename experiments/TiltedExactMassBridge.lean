import WeightedMinorArcBridge
import EvenReserveExactTarget
open scoped BigOperators
namespace Erdos287

/-- When the total reserve numerator is strictly below one period,
modular coverage transfers to an exact weighted sum. -/
theorem residue_target_exact_below (Q:ℕ) [NeZero Q] (J S:Finset ℕ)
    (w:ℕ→ℕ) (k:ℕ) (hS:S⊆J) (hJ:∑ j∈J,w j<Q) (hk:k<Q)
    (hm:∑ j∈S,(w j:ZMod Q)=(k:ZMod Q)):
    ∑ j∈S,w j=k := by
  have hn:∑ j∈S,w j<Q:=(Finset.sum_le_sum_of_subset_of_nonneg hS (by intros;omega)).trans_lt hJ
  rw [←Nat.cast_sum,ZMod.natCast_eq_natCast_iff'] at hm
  simpa [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hk] using hm

/-- Exact rational mass when the LCM-cleared numerator is below a
period. The upper bound is an actual mass restriction, not an
assumption about the closeness of a probabilistic sample. -/
theorem reserve_residue_exact_mass (Q:ℕ) [NeZero Q] (J S:Finset ℕ)
    (k:ℕ) (hS:S⊆J) (hJ:∑ j∈J,Q/j<Q) (hk:k<Q)
    (hdiv:∀ j∈J,0<j∧j∣Q)
    (hm:∑ j∈S,(↑(Q/j:ℕ):ZMod Q)=(k:ZMod Q)):
    gridMass S=(k:ℚ)/Q := by
  have hN:=residue_target_exact_below Q J S (fun j=>Q/j) k hS hJ hk hm
  have hQ: (Q:ℚ)≠0:=by exact_mod_cast (NeZero.ne Q)
  have he:(Q:ℚ)*gridMass S=∑ j∈S,((Q/j:ℕ):ℚ):=by
    unfold gridMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hd:=hdiv j (hS hj)
    have hn:(j:ℚ)≠0:=by exact_mod_cast hd.1.ne'
    have hmul:((Q/j:ℕ):ℚ)*j=Q:=by exact_mod_cast Nat.div_mul_cancel hd.2
    field_simp
    linarith
  rw [←Nat.cast_sum,hN] at he
  apply (eq_div_iff hQ).2
  linarith

/-- Joining high-row omissions and an independently verified exact
smooth correction uses only the already protected even geometry.
Both repair sets may be chosen together if they are disjoint. -/
theorem protected_two_reserve_exact (a M:ℕ) (H A B:Finset ℕ)
    (ha:a≤M) (hH:H⊆Finset.Icc a M) (hend:a∉H∧M∉H)
    (hsep:separatedHoles H)
    (hA:A⊆safeEvenBaseline (Finset.Icc a M) H ∅ a M)
    (hB:B⊆safeEvenBaseline (Finset.Icc a M) H ∅ a M)
    (hd:Disjoint A B)
    (hm:gridMass A+gridMass B=gridMass (Finset.Icc a M\H)-1):
    gapSafe (Finset.Icc a M\(H∪A∪B)) a M ∧
      gridMass (Finset.Icc a M\(H∪A∪B))=1 := by
  have hs:gridMass (A∪B)=gridMass A+gridMass B:=by unfold gridMass;rw [Finset.sum_union hd]
  have hh:=even_reserve_exact_target a M H (A∪B) ha hH hend hsep
    (Finset.union_subset hA hB) (hs.trans hm)
  simpa [Finset.union_assoc] using hh
#print axioms residue_target_exact_below
#print axioms reserve_residue_exact_mass
#print axioms protected_two_reserve_exact
end Erdos287
