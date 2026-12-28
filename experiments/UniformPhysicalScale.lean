import GeneralLayerBuffer
import Mathlib.Tactic
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 1000000
/-- All fixed-degree polynomial growth is eventually below any growing
binary exponent, with constant factors allowed. -/
theorem eventual_poly_lt_binary (C t e:ℕ) (he:0<e):
    ∀ᶠ n:ℕ in atTop,C*n^t<2^(e*n) := by
  have hlim:Tendsto (fun n:ℕ=>(n:ℝ)^t/(2:ℝ)^n) atTop (𝓝 0):=
    tendsto_pow_const_div_const_pow_of_one_lt _ (by norm_num)
  have hw:=hlim.eventually (gt_mem_nhds (show (0:ℝ)<1/((C+1:ℕ):ℝ) by positivity))
  filter_upwards [hw] with n hn
  have h1:(n:ℝ)^t<((2:ℝ)^n)/((C+1:ℕ):ℝ):=by
    apply (lt_div_iff₀ (by positivity)).2
    have hh: (n:ℝ)^t < 1/((C+1:ℕ):ℝ)*(2:ℝ)^n:=(div_lt_iff₀ (by positivity)).mp hn
    calc
      _<(1/((C+1:ℕ):ℝ)*(2:ℝ)^n)*((C+1:ℕ):ℝ):=mul_lt_mul_of_pos_right hh (by positivity)
      _=(2:ℝ)^n:=by field_simp
      -- strictness follows directly by using hh instead of hh.le
  have h2:((C+1:ℕ):ℝ)*(n:ℝ)^t<(2:ℝ)^n:=by
    have hh:=(lt_div_iff₀ (show (0:ℝ)<((C+1:ℕ):ℝ) by positivity)).mp h1
    simpa [mul_comm] using hh
  have h3:(C+1)*n^t<2^n:=by exact_mod_cast h2
  calc
    _≤(C+1)*n^t:=Nat.mul_le_mul_right _ (by omega)
    _<2^n:=h3
    _≤_:=Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- A single fixed polynomial gap below the top scale supplies
all logarithmic-width inequalities used by the repair construction. -/
theorem eventual_uniform_physical_scale (d e E:ℕ) (hd:0<d) (he:0<e):
    ∀ᶠ n:ℕ in atTop,∀ M Q:ℕ, 2^n≤M→M≤2^(d*n)→2^(e*n)≤Q→Q*n^(E+7)≤M→
      let N:=d*n+2
      let W:=N^5
      0<W∧2*W≤Q∧Real.log (2*(Q:ℝ))≤N∧
      20*(Nat.log 2 M)^E≤M/(Q*W)∧100≤M/(Q*W) := by
  have hbinary:=eventual_poly_lt_binary (2*(d+2)^5) 5 e he
  filter_upwards [hbinary,eventually_ge_atTop (100*(d+2)^5+20*d^E*(d+2)^5:ℕ)] with n hbin hn
  intro M Q hMlo hMhi hQlo htop N W
  have hpos:0<(d+2)^5:=by positivity
  have hn1:1≤n:=by omega
  have hn2:n≤n^2:=by simpa using Nat.pow_le_pow_right hn1 (show 1≤2 by decide)
  have hN:N≤(d+2)*n:=by dsimp [N];nlinarith
  have hW:W≤(d+2)^5*n^5:=by
    dsimp [W]
    rw [←mul_pow]
    exact Nat.pow_le_pow_left hN _
  have hW0:0<W:=by dsimp [W,N];positivity
  have hQ0:0<Q:=(show 0<2^(e*n) by positivity).trans_le hQlo
  have hM0:0<M:=(show 0<2^n by positivity).trans_le hMlo
  have hQN:Q≤M:=by
    have hh:1≤n^(E+7):=Nat.one_le_pow _ _ hn1
    exact (by simpa using Nat.mul_le_mul_left Q hh : Q≤Q*n^(E+7)).trans htop
  have hl:Nat.log 2 M≤d*n:=by
    have hh:2^(Nat.log 2 M)≤M:=Nat.pow_log_le_self 2 hM0.ne'
    by_contra! hc
    have hh2:2^(d*n)<2^(Nat.log 2 M):=Nat.pow_lt_pow_right (by decide) hc
    omega
  have hlog:Real.log (2*(Q:ℝ))≤N:=by
    have hQr:(Q:ℝ)≤(2:ℝ)^(d*n):=by exact_mod_cast hQN.trans hMhi
    have hh:=Real.log_le_log (show (0:ℝ)<2*(Q:ℝ) by positivity)
      (mul_le_mul_of_nonneg_left hQr (by norm_num:0≤(2:ℝ)))
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
    have h2:Real.log 2≤1:=by linarith [Real.log_two_lt_d9]
    have h3:=mul_le_mul_of_nonneg_left h2 (show (0:ℝ)≤((d*n:ℕ):ℝ) by positivity)
    rw [Real.log_mul (by norm_num) (by positivity)]
    dsimp [N]
    push_cast at *
    linarith
  have h20:20*(Nat.log 2 M)^E*W≤n^(E+7):=by
    calc
      _≤20*(d*n)^E*((d+2)^5*n^5):=Nat.mul_le_mul (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hl _)) hW
      _=(20*d^E*(d+2)^5)*n^(E+5):=by rw [mul_pow,pow_add];ring
      _≤n^2*n^(E+5):=Nat.mul_le_mul_right _ (show 20*d^E*(d+2)^5≤n^2 from (by omega : 20*d^E*(d+2)^5≤n).trans hn2)
      _=_:=by rw [←pow_add];congr 1;omega
  have h100:100*W≤n^(E+7):=by
    have hc:100*(d+2)^5≤n^2:=by
      exact (by omega : 100*(d+2)^5≤n).trans hn2
    calc
      _≤100*((d+2)^5*n^5):=Nat.mul_le_mul_left _ hW
      _=(100*(d+2)^5)*n^5:=by ring
      _≤n^2*n^5:=Nat.mul_le_mul_right _ hc
      _=n^7:=by rw [←pow_add]
      _≤_:=Nat.pow_le_pow_right hn1 (by omega)
  refine ⟨hW0,?_,hlog,?_,?_⟩
  · have hh:=Nat.mul_le_mul_left 2 hW
    exact hh.trans (by simpa only [Nat.mul_assoc] using hbin.le.trans hQlo)
  · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hQ0 hW0)).2
    calc
      _=Q*(20*(Nat.log 2 M)^E*W):=by ring
      _≤Q*n^(E+7):=Nat.mul_le_mul_left Q h20
      _≤M:=htop
  · apply (Nat.le_div_iff_mul_le (Nat.mul_pos hQ0 hW0)).2
    calc
      _=Q*(100*W):=by ring
      _≤Q*n^(E+7):=Nat.mul_le_mul_left Q h100
      _≤M:=htop
#print axioms eventual_poly_lt_binary
#print axioms eventual_uniform_physical_scale
end Erdos287
