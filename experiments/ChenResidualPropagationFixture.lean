import ChenResidualPropagationExclusion
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def resFixture : Finset ℕ×Finset ℕ := (Finset.Icc 7 63,{7,63})
def resFixtureV:Finset ℕ:={7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35,36,38,39,40,42,44,45,46,48,50,51,52,54,55,56,57,58,60,62,63}
def resFixtureD:Finset ℕ:={7,31,33,36,38,40,42,44,46,48,50,52,54,58,60,62,63}
/-- The starting grid is compatible; after one round all
pin/omission and gap decisions are compatible, but their exact
residual grid fails. This does not depend on exhaustive subset search. -/
theorem res_fixture_start_pass:residualGridAllowed resFixture.1 resFixture.2 1:=by
  unfold residualGridAllowed resFixture
  decide +kernel
theorem res_fixture_one_step:residualGapStep 7 63 1 resFixture=(resFixtureV,resFixtureD):=by
  have hv : ∀ n∈(Finset.Icc 7 63:Finset ℕ),
      residualGridAllowed (Finset.Icc 7 63) (insert n {7,63}) 1 ↔ n∈resFixtureV := by
    unfold residualGridAllowed resFixtureV
    decide +kernel
  have hd : ∀ n∈(Finset.Icc 7 63:Finset ℕ),
      ¬residualGridAllowed ((Finset.Icc 7 63).erase n) {7,63} 1 ↔ n∈(∅:Finset ℕ) := by
    unfold residualGridAllowed
    decide +kernel
  have heV:(residualGridPropagate resFixture.1 resFixture.2 1).1=resFixtureV:=by
    ext n
    change n∈(Finset.Icc 7 63).filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hn,h⟩
      exact (hv n hn).mp h
    · intro hn
      have hI:resFixtureV⊆Finset.Icc 7 63:=by unfold resFixtureV;decide
      exact ⟨hI hn,(hv n (hI hn)).mpr hn⟩
  have heD:(residualGridPropagate resFixture.1 resFixture.2 1).2={7,63}:=by
    ext n
    change n∈({7,63}:Finset ℕ)∪(Finset.Icc 7 63).filter _ ↔ _
    simp only [Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (h|⟨hn,h⟩)
      · exact h
      · exact False.elim (Finset.notMem_empty _ ((hd n hn).mp h))
    · exact Or.inl
  change ((residualGridPropagate resFixture.1 resFixture.2 1).1,
    (residualGridPropagate resFixture.1 resFixture.2 1).2∪
      xingForcedNeighbors (residualGridPropagate resFixture.1 resFixture.2 1).1 7 63) = _
  rw [heV,heD]
  unfold xingForcedNeighbors resFixtureV resFixtureD
  decide +kernel
theorem res_fixture_grid_fails:
    resFixtureD⊆resFixtureV∧¬residualGridAllowed resFixtureV resFixtureD 1 := by
  unfold residualGridAllowed resFixtureV resFixtureD
  decide +kernel
theorem res_fixture_excludes (S:Finset ℕ) (hS:S⊆Finset.Icc 7 63)
    (hg:gapSafe S 7 63) (hs:∑ n∈S,(1:ℚ)/n=1):False := by
  apply residual_gap_iterate_exclusion 7 63 1 1 resFixture (by
    intro n hn
    exact (by decide : 0<7).trans_le (Finset.mem_Icc.mp hn).1) _ S hS _ hg hs
  · change ¬(residualGapStep 7 63 1 resFixture).2⊆(residualGapStep 7 63 1 resFixture).1∨_
    simp only [Function.iterate_one]
    rw [res_fixture_one_step]
    exact Or.inr res_fixture_grid_fails.2
  · intro n hn
    change n∈({7,63}:Finset ℕ) at hn
    rcases Finset.mem_insert.mp hn with rfl|hn
    · exact hg.1
    · have he:=Finset.mem_singleton.mp hn
      simpa [he] using hg.2.1
#print axioms res_fixture_start_pass
#print axioms res_fixture_one_step
#print axioms res_fixture_grid_fails
#print axioms res_fixture_excludes
end
end Erdos287
