import PrimeAlignmentBarrier
/-- Finite version of the smooth-site alignment counterexample. Every
chosen multiple of four in the interior supplies a safe removal, and
all sites congruent to 2 mod 4 supply holes. -/
theorem phase_lower_counts (a b : ℕ) (F : Finset ℕ) :
    ((Finset.Ioo a b).filter fun i=>i%4=0 ∧ i∈F).card ≤
      (safeInterior (phasePattern a b F) a b).card ∧
    ((Finset.Icc a b).filter fun i=>i%4=2).card ≤
      (holes (phasePattern a b F) a b).card := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hI,h4,hF⟩ := Finset.mem_filter.mp hi
    obtain ⟨ha,hb⟩ := Finset.mem_Ioo.mp hI
    exact (phase_safe_exact a b F i).mpr ⟨ha,hb,h4,hF⟩
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hI,h4⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hI,?_⟩
    intro h
    rcases (Finset.mem_filter.mp h).2 with ho|he
    · omega
    · omega
#print axioms phase_lower_counts
/-- Simple actual finite pattern with many safe removals and holes,
yet no safe removal divisible by a prime above 10. -/
-- use explicit set instead of undecidable universal over Nat
def exampleF : Finset ℕ := {4,8,12,16,20,24,28,32,36,40,48,56,60,64,72,80,84,96,100}
theorem example_phase : gapSafe (phasePattern 1 101 exampleF) 1 101 ∧
    19≤(safeInterior (phasePattern 1 101 exampleF) 1 101).card ∧
    25≤(holes (phasePattern 1 101 exampleF) 1 101).card ∧
    ∀ i∈safeInterior (phasePattern 1 101 exampleF) 1 101,
      ∀ p∈Finset.Icc 11 101,p.Prime → ¬p∣i := by
  refine ⟨phase_gap_safe _ _ _ (by decide) (by decide) (by decide),?_⟩
  decide +kernel
#print axioms example_phase
