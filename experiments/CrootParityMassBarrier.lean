import CrootCrossRowCompensation
namespace Erdos287
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem croot_mass_mono (S T : Finset ℕ) (h : S ⊆ T) :
    crootMass S ≤ crootMass T := by
  unfold crootMass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun n hn hnot => by positivity)

def parityOddCore : Finset ℕ := mrA.filter fun n =>
  n % 2 = 1 ∨ n = 100 ∨ n = 730 ∨ n-1 ∉ mrA ∨ n+1 ∉ mrA

def parityEvenCore : Finset ℕ := (Finset.Icc 100 730).filter fun n => n % 2 = 0

theorem parity_odd_core_mass : 1 < crootMass parityOddCore := by decide +kernel
theorem parity_even_core_mass : crootMass parityEvenCore < 1 := by decide +kernel
theorem parity_even_core_margin : 1 < crootMass parityEvenCore + 1/730 := by decide +kernel

-- Deleting only even sites cannot bring this particular starting pattern to 1.
theorem parity_odd_retention_barrier (S : Finset ℕ) (hS : S ⊆ mrA)
    (hg : gapSafe S 100 730)
    (ho : ∀ n ∈ mrA, n % 2 = 1 → n ∈ S) : 1 < crootMass S := by
  apply lt_of_lt_of_le parity_odd_core_mass
  apply croot_mass_mono
  intro n hn
  obtain ⟨ha, h⟩ := Finset.mem_filter.mp hn
  have hb : 100 ≤ n ∧ n ≤ 730 := Finset.mem_Icc.mp
    (Finset.mem_sdiff.mp ha).1
  rcases h with h|h|h|h|h
  · exact ho n ha h
  · exact h ▸ hg.1
  · exact h ▸ hg.2.1
  · by_cases he : n=100
    · exact he ▸ hg.1
    have hh := hg.2.2 (n-1) (by omega) (by omega)
    rcases hh with hh|hh
    · exact False.elim (h (hS hh))
    · have hn' : n-1+1=n := by omega
      rwa [hn'] at hh
  · by_cases he : n=730
    · exact he ▸ hg.2.1
    exact (hg.2.2 n hb.1 (by omega)).resolve_right (fun hh => h (hS hh))

-- Retaining all evens is also impossible: one extra term already overshoots.
theorem parity_even_retention_barrier (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 100 730) (he : parityEvenCore ⊆ S) :
    crootMass S ≠ 1 := by
  intro hmass
  by_cases hh : S = parityEvenCore
  · rw [hh] at hmass
    exact (ne_of_lt parity_even_core_mass) hmass
  have hnot : ¬ S ⊆ parityEvenCore := fun hs => hh (Finset.Subset.antisymm hs he)
  obtain ⟨n, hn, hno⟩ := Finset.not_subset.mp hnot
  have hin : insert n parityEvenCore ⊆ S := Finset.insert_subset hn he
  have hb := Finset.mem_Icc.mp (hS hn)
  have hn0 : 0 < (n:ℚ) := by exact_mod_cast (show 0<n by omega)
  have hn730 : (n:ℚ) ≤ 730 := by exact_mod_cast hb.2
  have hr : (1:ℚ)/730 ≤ 1/n := (div_le_div_iff₀ (by norm_num) hn0).2 (by linarith)
  have hbound := croot_mass_mono _ _ hin
  unfold crootMass at hbound
  rw [Finset.sum_insert hno] at hbound
  change 1/(n:ℚ)+crootMass parityEvenCore ≤ crootMass S at hbound
  linarith [parity_even_core_margin]

#print axioms parity_odd_retention_barrier
#print axioms parity_even_retention_barrier
end
end Erdos287
