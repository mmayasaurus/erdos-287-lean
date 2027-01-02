import CompactPengNormalizationRatio
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin
set_option maxHeartbeats 1000000
def compactSingleNormalization (n U D:ℕ) (N:ℝ):ℝ:=
  ((preSieveModulus U D).totient:ℝ)*compactFrozenReal U D^(n+1)*(Real.log N)^(n+1)
theorem compact_single_normalization_cast (n U D:ℕ) (N:ℝ):
    (compactSingleNormalization n U D N:ℂ)=(frozenPrimeProduct U D^(n+1)*(Real.log N:ℂ)^(n+1))*((preSieveModulus U D).totient:ℂ):=by
  unfold compactSingleNormalization
  push_cast
  rw [compact_frozen_real_cast]
  ring
theorem compact_single_normalization_bounds (n U D:ℕ) (N:ℝ) (hN:1<N) (hv:1≤Real.log N):
    0<compactSingleNormalization n U D N ∧ compactSingleNormalization n U D N≤(preSieveModulus U D:ℝ)*(Real.log N)^(n+2+5):=by
  obtain ⟨hf,hf1⟩:=compact_frozen_real_bounds U D
  have hp:0<((preSieveModulus U D).totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (preSieveModulus_pos U D)
  have hp1:((preSieveModulus U D).totient:ℝ)≤preSieveModulus U D:=by exact_mod_cast Nat.totient_le _
  unfold compactSingleNormalization
  refine ⟨by positivity,?_⟩
  calc
    _≤(preSieveModulus U D:ℝ)*1*(Real.log N)^(n+1):=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hp1 (pow_le_one₀ hf.le hf1) (by positivity) (by positivity)) (by positivity)
    _≤_:=by rw [mul_one]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (by omega)) (by positivity)
theorem compact_zero_single_normalization_ratio (n U D:ℕ) (N:ℝ) (hN:1<N):
    compactZeroNormalization (n+2) U D N/compactSingleNormalization n U D N=Real.log N:=by
  have hw:0<(preSieveModulus U D:ℝ):=by exact_mod_cast preSieveModulus_pos U D
  have hf:= (compact_frozen_real_bounds U D).1
  have hn:= Real.log_pos hN
  unfold compactZeroNormalization compactSingleNormalization
  rw [compact_totient_frozen,pow_add,pow_add,pow_succ (compactFrozenReal U D) n,pow_succ (Real.log N) n]
  field_simp [hw.ne',hf.ne',hn.ne']
  <;> ring
#print axioms compact_single_normalization_cast
#print axioms compact_single_normalization_bounds
#print axioms compact_zero_single_normalization_ratio
end
end Erdos287.CompactPole
