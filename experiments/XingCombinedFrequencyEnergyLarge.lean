import XingLowFrequencyScaleLarge
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Join the previously separate low- and high-frequency estimates
on one common pool and one common threshold. -/
theorem xing_combined_frequency_energy_large (k:ℕ) (hk:64≤k) :
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B:Finset ℕ,∀ f:ℤ,
      B.card≤2^(5*h/2) →
      (2:ℤ)^(7*h/4)≤f → 2*f≤(xingOddLCM (2^y):ℤ) →
      (2:ℚ)^(h/3)≤
        ∑ n∈((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣xingOddLCM (2^y))\B,
          ((2:ℚ)*(xingDist f n).toNat/n)^2 := by
  filter_upwards [xing_dyadic_phase_energy_large k hk,eventually_ge_atTop (64:ℕ)] with h hh h64
  obtain ⟨y,hy,hpool,he⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B f hB hf hfQ
  let Q:=xingOddLCM (2^y)
  let S:Finset ℕ:=(Finset.Icc (2^(3*h-1)) (2^(3*h))).filter
          fun n=>0<n∧n∣Q
  have hSn:S.Nonempty:=Finset.card_pos.mp (lt_of_lt_of_le (by positivity : 0<2^(3*h-3*h/32)) hpool)
  obtain ⟨n,hn⟩:=hSn
  obtain ⟨hnm,hn0,hnd⟩:=Finset.mem_filter.mp hn
  have hLQ:(2:ℕ)^(3*h-1)≤Q:=
    (Finset.mem_Icc.mp hnm).1.trans (Nat.le_of_dvd (xing_odd_lcm_pos _) hnd)
  have hZL:(2:ℕ)^(2*h)<2^(3*h-1):=Nat.pow_lt_pow_right (by decide) (by omega)
  have hZLI:(2:ℤ)^(2*h)<2^(3*h-1):=by exact_mod_cast hZL
  have hZQ:(2:ℤ)^(2*h)<(Q:ℤ):=by exact_mod_cast hZL.trans_le hLQ
  by_cases hlow:2*f≤(2:ℤ)^(2*h)
  · exact xing_low_frequency_scale_large h y h64 B f hB hf (hlow.trans hZLI.le) hpool
  · have hhigh:(2:ℤ)^(2*h)<2*f:=by omega
    have hQ':2*f+(2:ℤ)^(2*h)<2*(Q:ℤ):=by change 2*f≤(Q:ℤ) at hfQ;omega
    exact (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show h/3≤h/2 by omega)).trans
      (he B f hB hhigh hQ')

#print axioms xing_combined_frequency_energy_large
end Erdos287
