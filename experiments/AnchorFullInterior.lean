module
public import AnchorGapCountsEventually
public import AnchorLengthMargins
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Fixed-width interior theorem with no adjacent gap-feasibility
qualification. Every hypothetical counterexample lies strictly inside
both the geometric and mass-feasible bands by any fixed number of terms
for sufficiently large largest denominator. -/
theorem eventually_full_cardinality_interior (J : Nat) :
    ∃ B : Nat,∀ a b : Nat,B ≤ b→∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      J<(a::ys).length ∧
      (∀ j : Nat,j ≤ J →
        a+(a::ys).length+j-1 ≤ b ∧
        b ≤ a+2*((a::ys).length-j-1) ∧
        sizeMinMass a b ((a::ys).length+j)<1 ∧
        1<sizeMaxMass a b ((a::ys).length-j)) := by
  obtain ⟨B1,hB1⟩ := eventually_both_gap_counts_unbounded (2*J)
  obtain ⟨B2,hB2⟩ := eventually_nearby_lengths_interior J
  refine ⟨max B1 B2,?_⟩
  intro a b hb ys h hm
  have hg := h.2.2.1
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hs := gap_index_distance (a::ys) hg 0 ys.length (by omega) (by simp)
  rw [hlast] at hs
  simp only [List.getElem_cons_zero] at hs
  let t := b-a-ys.length
  have ht : t ≤ ys.length := by dsimp [t];omega
  have hr : b=a+ys.length+t := by dsimp [t];omega
  obtain ⟨h1,h2⟩ := hB1 a b ((le_max_left _ _).trans hb) ys h hm t ht hr
  obtain ⟨hm1,hm2⟩ := hB2 a b ((le_max_right _ _).trans hb) ys h hm
  have hn : (a::ys).length=ys.length+1 := rfl
  refine ⟨by omega,?_⟩
  intro j hj
  have hlo : a+(a::ys).length+j-1 ≤ b := by omega
  have hhi : b ≤ a+2*((a::ys).length-j-1) := by omega
  exact ⟨hlo,hhi,hm1 j hj hlo,hm2 j hj (by omega) hhi⟩
#print axioms eventually_full_cardinality_interior
end Erdos287
