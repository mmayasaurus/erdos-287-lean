import CompactPengPairStageSplit
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000

def compactSelbergLevel (N:ℝ):ℕ:=⌊N^(1/(2*(10:ℝ)^8))⌋₊

theorem compact_selberg_level_scales (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    2≤compactSelbergLevel N ∧
      4*log (compactMiddleScale N)≤(1/(10:ℝ)^9)*log (compactSelbergLevel N:ℝ) ∧
      ((compactSelbergLevel N:ℝ)^2)≤N^(1/(10:ℝ)^8):=by
  have hvbig:=compact_peng_log_ge_thousand k N (by omega) hscale
  have hv:(10:ℝ)^20≤log N:=(by norm_num:(10:ℝ)^20≤2^1000).trans hvbig
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  let x:=N^(1/(2*(10:ℝ)^8))
  have hx:0<x:=rpow_pos_of_pos hN _
  have hlx:log x=log N/(2*(10:ℝ)^8):=by unfold x;rw [log_rpow hN];ring
  have hlog:3≤log x:=by rw [hlx];norm_num at hv ⊢;linarith only [hv]
  have hx3:3≤x:=by linarith only [log_le_self hx.le,hlog]
  have hf2:2≤⌊x⌋₊:=Nat.le_floor (by norm_num;linarith)
  have hf0:0<(⌊x⌋₊:ℝ):=by exact_mod_cast (show 0<⌊x⌋₊ by omega)
  have hfx:x≤2*(⌊x⌋₊:ℝ):=by linarith [Nat.lt_floor_add_one x]
  have hlogf:log x-1≤log (⌊x⌋₊:ℝ):=by
    have H:=log_le_log hx hfx
    rw [log_mul (by norm_num) hf0.ne'] at H
    linarith [log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hmid:log (compactMiddleScale N)=log N/(10:ℝ)^18:=by
    unfold compactMiddleScale
    rw [log_rpow hN];ring
  refine ⟨hf2,?_,?_⟩
  · rw [hmid]
    change 4*(log N/(10:ℝ)^18)≤(1/(10:ℝ)^9)*log (⌊x⌋₊:ℝ)
    rw [hlx] at hlogf
    norm_num at hv hlogf ⊢
    linarith only [hv,hlogf]
  · change (⌊x⌋₊:ℝ)^2≤_
    calc
      _≤x^2:=pow_le_pow_left₀ (by positivity) (Nat.floor_le hx.le) _
      _=_:=by unfold x;rw [←Real.rpow_mul_natCast hN.le];norm_num
#print axioms compact_selberg_level_scales
end
end Erdos287.CompactPole
