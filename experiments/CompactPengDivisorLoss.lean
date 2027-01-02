import CompactPengCompletionHeight
import DivisorPowerBudget
namespace Erdos287.CompactPole
/-- The elementary effective divisor bound in DivisorPowerBudget
provides the small exponent loss directly, without a divisor mean. -/
theorem compact_peng_divisor_card (k n r:ℕ) (x:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hn:0<n) (hnx:(n:ℝ)≤x^3) (hr:0<r) (hrk:r≤k^8) :
    (n.divisors.card:ℝ)≤x^(4/(r:ℝ)) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  have hcard0:0<n.divisors.card:=Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  have hcardR:0<(n.divisors.card:ℝ):=by exact_mod_cast hcard0
  have hbudget:((r+1:ℕ):ℝ)^(r*2^r)*n≥(n.divisors.card:ℝ)^r:=by
    exact_mod_cast Erdos287.divisor_power_budget n r hn hr
  have hlog:=Real.log_le_log (pow_pos hcardR _) hbudget
  rw [Real.log_mul (by positivity) hn0.ne',Real.log_pow,Real.log_pow] at hlog
  have hlogn:=Real.log_le_log hn0 hnx
  rw [Real.log_pow] at hlogn
  norm_num only [Nat.cast_ofNat] at hlogn
  have hA:((r+1:ℕ):ℝ)≤(2:ℝ)^(r+1):=by
    exact_mod_cast (Nat.lt_two_pow_self (n:=r+1)).le
  have hlogr:=Real.log_le_log (by positivity:0<((r+1:ℕ):ℝ)) hA
  rw [Real.log_pow] at hlogr
  have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hlogr':Real.log ((r+1:ℕ):ℝ)≤(r+1:ℕ):=hlogr.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (r+1)))
  have hnp:r*(r+1)≤2^(2*r+1):=by
    have hr1:r≤2^r:=Nat.lt_two_pow_self.le
    have hr2:r+1≤2^(r+1):=Nat.lt_two_pow_self.le
    calc
      _≤2^r*2^(r+1):=Nat.mul_le_mul hr1 hr2
      _=_:=by rw [←pow_add];congr 1;omega
  have hE:r*2^r*(r+1)≤2^(3*r+1):=by
    calc
      _=r*(r+1)*2^r:=by ring
      _≤2^(2*r+1)*2^r:=Nat.mul_le_mul_right _ hnp
      _=_:=by rw [←pow_add];congr 1;omega
  have hA8:0<k^8:=by positivity
  have hE':3*r+1≤1024*k^8-3:=by omega
  have hReal:((r*2^r*(r+1):ℕ):ℝ)≤(2:ℝ)^(1024*k^8-3):=by
    exact_mod_cast hE.trans (Nat.pow_le_pow_right (by norm_num) hE')
  have hbound:((r*2^r:ℕ):ℝ)*Real.log ((r+1:ℕ):ℝ)≤Real.log x:=by
    calc
      _≤((r*2^r:ℕ):ℝ)*((r+1:ℕ):ℝ):=mul_le_mul_of_nonneg_left hlogr' (Nat.cast_nonneg _)
      _≤(2:ℝ)^(1024*k^8-3):=by exact_mod_cast hReal
      _≤_:=compact_peng_log_lower k x (by omega) hx
  apply Real.le_rpow_of_log_le hx0
  have hh:(r:ℝ)*Real.log (n.divisors.card:ℝ)≤4*Real.log x:=by
    linarith only [hlog,hlogn,hbound]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hr0).2
  simpa [mul_comm (r:ℝ)] using hh
/-- The exact fixed-order loss required by the near-diagonal estimates. -/
theorem compact_peng_divisor_power (k n J:ℕ) (x:ℝ) (hk:1000≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hn:0<n) (hnx:(n:ℝ)≤x^3) (hJ:J≤k) :
    (n.divisors.card:ℝ)^J≤x^(1/(10:ℝ)^18) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  by_cases hJ0:J=0
  · subst J
    rw [pow_zero]
    exact Real.one_le_rpow (by linarith only [compact_peng_inner_ge k x (by omega) hx]) (by positivity)
  · let r:=4*J*10^18
    have hr:0<r:=by dsimp [r];positivity
    have hseven:4*10^18≤k^7:=(by norm_num:4*10^18≤1000^7).trans (Nat.pow_le_pow_left hk 7)
    have hrk:r≤k^8:=by
      dsimp [r]
      calc
        _=J*(4*10^18):=by ring
        _≤k*k^7:=Nat.mul_le_mul hJ hseven
        _=_:=by rw [←pow_succ']
    have hc:=compact_peng_divisor_card k n r x (by omega) hx hn hnx hr hrk
    have hp:=pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) hc J
    have hJR:(J:ℝ)≠0:=by exact_mod_cast hJ0
    have he:(4/(r:ℝ))*(J:ℝ)=1/(10:ℝ)^18:=by
      dsimp [r]
      push_cast
      field_simp
      ring
    rw [←Real.rpow_mul_natCast hx0.le,he] at hp
    exact hp
#print axioms compact_peng_divisor_card
#print axioms compact_peng_divisor_power
end Erdos287.CompactPole
