import ForbiddenParityPhases
import GapLowerSpan
open scoped BigOperators
/-- Ordinary PNT supplies arbitrarily many disjoint parity defects in a fixed tail
band, using the already verified forbidden-prime theorem. -/
theorem eventually_unit_gap_count (R : ℕ) :
    ∃ B : ℕ,∀ M≥B,∀ xs : List ℕ, Erdos287.Counterexample xs →
      (∀ d∈xs,d≤M) →
      (∃ a∈xs,10*a≤7*M) → (∃ b∈xs,8*M≤10*b) →
      R≤(oneGaps xs.toFinset 0 M).card := by
  obtain ⟨B,hB⟩ := Erdos287.eventually_forbidden_blocks R
  refine ⟨B,?_⟩
  intro M hM xs hx hmax ha hb
  obtain ⟨T,hTc,hT,hTd⟩ := hB M hM xs hx hmax
  classical
  have hw : ∀ z : ↥T,∃ i,z.val.1 ≤ i ∧ i < z.val.2 ∧ i∈xs ∧ i+1∈xs := by
    intro z
    obtain ⟨h7,horder,h8,hpar,hno1,hno2⟩ := hT z.val z.property
    obtain ⟨a,ha,hal⟩ := ha
    obtain ⟨b,hb,hbu⟩ := hb
    have hgap : ∀ i,z.val.1 ≤ i → i < z.val.2 → i∈xs.toFinset ∨ i+1∈xs.toFinset := by
      intro i hi hj
      obtain h := Erdos287.gap_two_internal_hit xs i hx.2.2.1
        ⟨a,ha,by omega⟩ ⟨b,hb,by omega⟩
      simpa using h
    obtain ⟨i,hi,hj,hiS,hjS⟩ := opposite_holes_force_unit xs.toFinset z.val.1 z.val.2 hgap (by simpa using hno1) (by simpa using hno2) hpar
    exact ⟨i,hi,hj,by simpa using hiS,by simpa using hjS⟩
  choose f hf using hw
  let g : ↥T→ℕ := fun z=>f z+1
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hsep := hTd x.val x.property y.val y.property hn
    obtain ⟨ha,hb,_,_⟩ := hf x
    obtain ⟨hc,hd,_,_⟩ := hf y
    dsimp [g] at he
    omega
  have hsub : Finset.univ.image g⊆oneGaps xs.toFinset 0 M := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1,h2,h3,h4⟩ := hf i
    have hM := hmax _ h4
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [g];omega,hM⟩, by simpa [g] using h4,by simpa [g] using h3⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe,hTc] at hh
  exact hh
#print axioms eventually_unit_gap_count
