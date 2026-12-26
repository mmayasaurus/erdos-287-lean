import QuantitativePrimeRuns
import SafeDensity
open scoped BigOperators
theorem run_start_cardinality (S : Finset ℕ) (a b : ℕ)
    (hab : a≤b) (hS : S⊆Finset.Icc a b) (hg : gapSafe S a b) :
    (unitRunStarts S a b).card + (b-a+2) ≤ 2*S.card ∧
    S.card+(unitRunStarts S a b).card ≤ b-a+1 := by
  classical
  let R := unitRunStarts S a b
  have hu : R.image (fun i=>i+1)⊆oneGaps S a b := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hiS,hjS,hno⟩ := Finset.mem_filter.mp hi
    have hjb := (Finset.mem_Icc.mp (hS hjS)).2
    obtain ⟨hil,hih⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hjb⟩,hjS,by simpa using hiS⟩
  have hh : R.image (fun i=>i-1)⊆holes S a b := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi,hiS,hjS,hno⟩ := Finset.mem_filter.mp hi
    obtain ⟨hil,hih⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hno⟩
  have huc := Finset.card_le_card hu
  rw [Finset.card_image_of_injective _ (fun i j h=>by omega)] at huc
  have hhc := Finset.card_le_card hh
  rw [Finset.card_image_of_injOn (show Set.InjOn (fun i:ℕ=>i-1) ↑R from by
    intro i hi j hj he
    have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (show i∈R from hi)).1).1
    have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (show j∈R from hj)).1).1
    change i-1=j-1 at he
    omega)] at hhc
  have h := gap_count_identity S a b hab hS hg
  have hc := Finset.card_sdiff_of_subset hS
  rw [Nat.card_Icc] at hc
  have hs := Finset.card_le_card hS
  rw [Nat.card_Icc] at hs
  unfold holes at h hhc
  rw [hc] at h hhc
  change R.card+(b-a+2)≤2*S.card ∧ S.card+R.card≤b-a+1
  omega
#print axioms run_start_cardinality
