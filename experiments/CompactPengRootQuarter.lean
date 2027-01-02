import CompactPengRootPrefactor
namespace Erdos287.CompactPole
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
attribute [local irreducible] compactRootPrefactor

/-- The actual root contribution fits one quarter of the reference
mass at the reduced scale, with the same elementary pre-sieve bound. -/
theorem compact_peng_root_quarter (k B:ℕ) (hB:B=4*10^18) (D W x:ℝ)
    (hk:10^6≤k) (hD:1≤D) (hW:1≤W) (hDb:D≤(2:ℝ)^(k^10))
    (hWb:W≤D*(4:ℝ)^(2^(2*k^6):ℕ))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    1000*D*x*Real.log x*(100*Real.log x)^B*
      Real.exp (-((Real.log x)^(1/100:ℝ))/4) <
    x/(4*10^8*W*(k:ℝ)^(4*k)*(Real.log x)^k) := by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hv:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv0:0<Real.log x:=lt_of_lt_of_le (by positivity) hv
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hW0:0<W:=by linarith only [hW]
  have hD0:0<D:=by linarith only [hD]
  have hP:0<compactRootPrefactor k D W (Real.log x):=by unfold compactRootPrefactor;positivity
  have hk' : 26≤k:=by omega
  have hlog := compact_peng_root_prefactor_log k D W x hk hD hW hDb hWb hx
  have hdec : compactRootPrefactor k D W (Real.log x) * Real.exp (-((Real.log x)^(1/100:ℝ))/4)<1 :=
    compact_peng_normalized_root_decay k x (compactRootPrefactor k D W (Real.log x)) hk' hx hP hlog
  have hden : 0 < (4*10^8*W*(k:ℝ)^(4*k)*(Real.log x)^k) := by positivity
  have hmul : (1000*D*x*Real.log x*(100*Real.log x)^B*
      Real.exp (-((Real.log x)^(1/100:ℝ))/4))*(4*10^8*W*(k:ℝ)^(4*k)*(Real.log x)^k)<x := by
    calc
      _=x*(compactRootPrefactor k D W (Real.log x)*
        Real.exp (-((Real.log x)^(1/100:ℝ))/4)):=by
        unfold compactRootPrefactor
        rw [←hB]
        rw [pow_succ (Real.log x) k]
        ring
      _<x*1:=mul_lt_mul_of_pos_left hdec hx0
      _=x:=mul_one _
  exact (lt_div_iff₀ hden).2 hmul
#print axioms compact_peng_root_quarter
end Erdos287.CompactPole
