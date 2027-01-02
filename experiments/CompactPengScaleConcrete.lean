import CompactPengScaleFromM
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- The pre-sieve logarithmic budget from Peng's elementary bounds.
D is the template modulus, W the actual pre-sieve modulus and U its
prime cutoff. We keep the elementary bound on W explicit. -/
theorem compact_peng_presieve_log (k:ℕ) (D W:ℝ) (hk:26≤k)
    (hD:0<D) (hW:0<W) (hDb:D≤(2:ℝ)^(k^10))
    (hWb:W≤D*(4:ℝ)^(2^(2*k^6):ℕ)) :
    Real.log ((10:ℝ)^100*D*W*k)≤(2:ℝ)^(3*k^6) := by
  let U:ℕ:=2^(2*k^6)
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have h2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have h4:Real.log 4≤2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num;linarith
  have h10:Real.log 10≤10:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(10:ℝ))]
  have hlogD:=Real.log_le_log hD hDb
  rw [Real.log_pow] at hlogD
  have hlogD':Real.log D≤(k^10:ℕ):=by nlinarith [mul_nonneg (show 0≤((k^10:ℕ):ℝ) by positivity) (show 0≤1-Real.log 2 by linarith)]
  have hlogW:=Real.log_le_log hW hWb
  rw [Real.log_mul hD.ne' (by positivity),Real.log_pow] at hlogW
  have hlogW':Real.log W≤Real.log D+2*(U:ℝ):=by
    change Real.log W≤Real.log D+2*((2^(2*k^6):ℕ):ℝ)
    nlinarith [mul_nonneg (show 0≤((2^(2*k^6):ℕ):ℝ) by positivity) (show 0≤2-Real.log 4 by linarith)]
  have hk5:10≤k^5:=by
    calc
      _ ≤ 2^5:=by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hkU:k^10≤U:=by
    have hE:10*k≤2*k^6:=by nlinarith [show k^5*k=k^6 by ring]
    calc
      _ ≤ (2^k)^10:=Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(k*10):=by rw [←pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hkU':k≤U:=(by simpa using Nat.pow_le_pow_right (show 0<k by omega) (show 1≤10 by norm_num) : k≤k^10).trans hkU
  have h1000:1000≤U:=by
    have hk6:5≤k^6:=by
      calc
        _ ≤ 2^6:=by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    exact (by norm_num :1000≤2^10).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlogk:=Real.log_le_self hk0.le
  have hR1:(k^10:ℕ)≤(U:ℝ):=by exact_mod_cast hkU
  have hR2:(k:ℝ)≤U:=by exact_mod_cast hkU'
  have hR3:(1000:ℝ)≤U:=by exact_mod_cast h1000
  have hS:Real.log ((10:ℝ)^100*D*W*k)≤8*(U:ℝ):=by
    rw [Real.log_mul (by positivity) hk0.ne',Real.log_mul (by positivity) hW.ne',Real.log_mul (by positivity) hD.ne',Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  apply hS.trans
  have hcast:(U:ℝ)=(2:ℝ)^(2*k^6):=by dsimp [U];norm_cast
  rw [hcast,show (8:ℝ)=2^3 by norm_num,←pow_add]
  have hk6:3≤k^6:=by
    calc
      _≤2^6:=by norm_num
      _≤_:=Nat.pow_le_pow_left (by omega) _
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The spectral constant's explicit double exponent is covered
by the same bracket cap at dimensions k with 3 k^6≥10^24. -/
theorem compact_peng_spectral_log (k:ℕ) (hk:10^4≤k) :
    Real.log ((2:ℝ)^((2:ℝ)^(10^24:ℕ)))≤(2:ℝ)^(3*k^6) := by
  have hK:10^24≤k^6:=by
    have h:=Nat.pow_le_pow_left hk 6
    convert h using 1 <;> norm_num
  have h2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  rw [Real.log_rpow (by norm_num :0<(2:ℝ))]
  calc
    _ ≤ (2:ℝ)^(10^24:ℕ) := by
      exact (mul_le_mul_of_nonneg_left h2 (show 0≤(2:ℝ)^(10^24:ℕ) by positivity)).trans_eq (mul_one _)
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

#print axioms compact_peng_presieve_log
#print axioms compact_peng_spectral_log
end Erdos287.CompactPole
