import CompactPengSmallProfileMellin
import CompactPengKernelAllCellBudget
import Mathlib.Tactic
open scoped FourierTransform Nat
namespace Erdos287.CompactPole
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem compact_small_mellin_budget_same (k:ℕ) (hk:2000≤k) (a:ℝ) (u:ℝ→ℝ)
    (ha:0<a) (ha':a≤1/2) (haLow:1/a≤(k:ℝ)^3)
    (hu:ContDiff ℝ (60*k+60:ℕ) u) (h1:∀ t≥1,u t=0)
    (hD:∀ j≤60*k+60,∀ t:ℝ, |iteratedDeriv j u t|≤(2*((60*k+60:ℕ)+1):ℝ)^j) :
    let m:=60*k+60
    ∀ s:ℝ, 4*((1+|s|)^m*‖compactSmallMellin u a s‖)≤(2:ℝ)^(k^3) := by
  let m:=60*k+60
  change ∀ s:ℝ, 4*((1+|s|)^m*‖compactSmallMellin u a s‖)≤(2:ℝ)^(k^3)
  intro s
  have h:=compact_small_mellin_decay u a (2*(m+1:ℕ)) s m ha ha' (by positivity) hu (by simpa [m, Nat.cast_add, Nat.cast_one] using hD) h1
  have hbase:1+5*(2*(m+1:ℕ):ℝ)/a≤(k:ℝ)^6:=by
    have hm:m+1≤k^2:=by dsimp [m];nlinarith
    have hm':(m+1:ℕ)≤(k:ℝ)^2:=by exact_mod_cast hm
    have hmul:5*(2*(m+1:ℕ):ℝ)/a≤10*(k:ℝ)^5:=by
      calc
        _=10*(m+1:ℕ)*(1/a):=by ring
        _≤10*(k:ℝ)^2*(k:ℝ)^3:=by gcongr
        _=_:=by ring
    have hk':(2000:ℝ)≤k:=by exact_mod_cast hk
    have hpow:1≤(k:ℝ)^5:=one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0≤(k:ℝ)-11 by linarith) (show 0≤(k:ℝ)^5 by positivity)]
  have hk48:(48:ℝ)≤k:=by exact_mod_cast (show 48≤k by omega)
  have hk16:(16:ℝ)≤k:=by exact_mod_cast (show 16≤k by omega)
  have hexp:1+m+6*m≤k*k:=by dsimp [m];nlinarith
  have hKaux (j:ℕ):j≤2^j:=by
    induction j with
    | zero=>simp
    | succ j ih =>
      have hp:0<2^j:=by positivity
      rw [pow_succ]
      omega
  have hK:(k:ℝ)≤(2:ℝ)^k:=by exact_mod_cast hKaux k
  calc
    _≤4*(12*16^m*(1+5*(2*(m+1:ℕ):ℝ)/a)^m):=mul_le_mul_of_nonneg_left h (by norm_num)
    _=48*16^m*(1+5*(2*(m+1:ℕ):ℝ)/a)^m:=by ring
    _≤(k:ℝ)*(k:ℝ)^m*((k:ℝ)^6)^m:=by gcongr
    _=(k:ℝ)^(1+m+6*m):=by simp only [pow_mul,pow_add,pow_one]
    _≤(k:ℝ)^(k*k):=pow_le_pow_right₀ (by linarith [hk48]) hexp
    _≤((2:ℝ)^k)^(k*k):=pow_le_pow_left₀ (by positivity) hK _
    _=_:=by rw [←pow_mul]; congr 1; ring


#print axioms compact_small_mellin_budget_same
end Erdos287.CompactPole
