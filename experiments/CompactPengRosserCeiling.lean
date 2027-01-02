import CompactPengRosserScaleBudget
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000

/-- The integer ceiling preserves the initial calibrated linear-sieve
parameter, and its effect on the inverse parameter is explicitly paid. -/
theorem compact_rosser_ceiling (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    let Z:=⌈N^(1/4:ℝ)⌉₊
    let s:=log (compactRosserLevel N)/log (Z:ℝ)
    2≤Z ∧ 1<s ∧ s≤3 ∧
      (2*exp eulerMascheroniConstant)/s ≤
        (2*exp eulerMascheroniConstant)/(4*(10767/20000-1/10^7:ℝ))+6/10^8:=by
  let β:ℝ:=10767/20000-1/10^7
  let T:=N^(1/4:ℝ)
  let Z:=⌈T⌉₊
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hv:(10:ℝ)^20≤log N:=(by norm_num:(10:ℝ)^20≤2^1000).trans
    (compact_peng_log_ge_thousand k N (by omega) hscale)
  have hβ:0<β:=by norm_num [β]
  have hT:0<T:=by unfold T;positivity
  have hlt:log T=log N/4:=by unfold T;rw [log_rpow hN];ring
  have hT2:2≤T:=by have H:=log_le_self hT.le;rw [hlt] at H;norm_num at hv;linarith only [H,hv]
  have hTZ:T≤(Z:ℝ):=Nat.le_ceil T
  have hZ2:2≤Z:=by exact_mod_cast hT2.trans hTZ
  have hZ0:0<(Z:ℝ):=by exact_mod_cast (show 0<Z by omega)
  have hZlog:0<log (Z:ℝ):=log_pos (by exact_mod_cast (show 1<Z by omega))
  have hlo:log N/4≤log (Z:ℝ):=by rw [←hlt];exact log_le_log hT hTZ
  have hUZ:(Z:ℝ)≤2*T:=by
    have H:=Nat.ceil_lt_add_one hT.le
    change (Z:ℝ)<T+1 at H
    linarith only [H,hT2]
  have hhi:log (Z:ℝ)≤log N/4+1:=by
    have H:=log_le_log hZ0 hUZ
    rw [log_mul (by norm_num) hT.ne',hlt] at H
    linarith only [H,log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hl:log (compactRosserLevel N)=β*log N:=by unfold compactRosserLevel β;rw [log_rpow hN]
  change 2≤Z ∧ 1<log (compactRosserLevel N)/log (Z:ℝ) ∧
    log (compactRosserLevel N)/log (Z:ℝ)≤3 ∧
    2*exp eulerMascheroniConstant/(log (compactRosserLevel N)/log (Z:ℝ))≤_
  rw [hl]
  have hs:1<β*log N/log (Z:ℝ):=by
    apply (lt_div_iff₀ hZlog).mpr
    norm_num [β] at hv ⊢
    linarith only [hv,hhi]
  have hs3:β*log N/log (Z:ℝ)≤3:=by
    apply (div_le_iff₀ hZlog).mpr
    norm_num [β] at hv ⊢
    linarith only [hv,hlo]
  refine ⟨hZ2,hs,hs3,?_⟩
  have hden:0<β*log N:=by positivity
  have hγ:exp eulerMascheroniConstant≤3:=
    ((exp_le_exp.mpr (eulerMascheroniConstant_lt_two_thirds.le.trans (by norm_num))).trans exp_one_lt_three.le)
  rw [div_div_eq_mul_div]
  calc
    _≤2*exp eulerMascheroniConstant*(log N/4+1)/(β*log N):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by positivity)) hden.le
    _=2*exp eulerMascheroniConstant/(4*β)+2*exp eulerMascheroniConstant/(β*log N):=by field_simp <;> ring
    _≤_:=by
      apply add_le_add le_rfl
      apply (div_le_iff₀ hden).mpr
      norm_num [β] at hv ⊢
      linarith only [hv,hγ]
#print axioms compact_rosser_ceiling
end
end Erdos287.CompactPole
