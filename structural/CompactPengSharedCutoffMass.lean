import CompactPengSharedCutoff
import CompactPengSmallMellinActualMass
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 1000000
theorem compact_shared_cutoff_mass (k : ℕ) (hk : 2000 ≤ k) (a : ℝ)
    (ha : 0<a) (ha' : a≤1/2) (haLow : 1/a≤(k:ℝ)^3) :
    let m := 60*k+60
    ∃ u : ℝ→ℝ, ContDiff ℝ m u ∧ Antitone u ∧
      (∀ t,0≤u t) ∧ (∀ t,u t≤1) ∧ (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
      (∀ j≤m,∀ t : ℝ, |iteratedDeriv j u t|≤(2*(m+1:ℕ):ℝ)^j) ∧
      (∀ s,4*((1+|s|)^m*‖compactSmallMellin u a s‖)≤(2:ℝ)^(k^3)) ∧
      (∫ s, compactSmallMellin u a s) = 1 := by
  let m := 60*k+60
  obtain ⟨u,hu,hanti,h0,h1,hStart,hEnd,hD⟩ := kernel_construct_cutoff m
  have hm : 2≤m := by dsimp [m]; omega
  have hmass := compact_small_mellin_mass_of_cutoff u a (2*(m+1:ℕ)) ha ha' (by positivity)
    (hu.of_le (by exact_mod_cast hm))
    (fun j hj t ↦ hD j (hj.trans hm) t) hStart hEnd
  have hB := compact_small_mellin_budget_same k hk a u ha ha' haLow hu hEnd (by simpa [m, Nat.cast_add, Nat.cast_one] using hD)
  exact ⟨u,hu,hanti,h0,h1,hStart,hEnd,hD,hB,hmass⟩
#print axioms compact_shared_cutoff_mass
end
end Erdos287.CompactPole
