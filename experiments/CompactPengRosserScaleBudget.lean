import CompactPengSelbergScales
namespace Erdos287.CompactPole
noncomputable section
open Real
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000

def compactRosserLevel (N:ℝ):ℝ:=N^(10767/20000-1/10^7:ℝ)

theorem compact_rosser_error_budget (k B:ℕ) (N:ℝ) (hk:10^6≤k)
    (hB:B≤10^18+10)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    ((10:ℝ)^30)^B/log (compactMiddleScale N/2)≤1/10^6:=by
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hE:100*B+100≤1024*k^8-3:=by
    have hK:(10^6:ℕ)^8≤k^8:=Nat.pow_le_pow_left hk 8
    norm_num at hK
    omega
  have hv: (2:ℝ)^(100*B+100)≤log N:=
    (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hE).trans
      (compact_peng_log_lower k N (by omega) hscale)
  let A:ℝ:=2^(100*B)
  have hA1:1≤A:=one_le_pow₀ (by norm_num)
  have hA0:0≤A:=by linarith
  rw [pow_add] at hv
  change A*(2:ℝ)^100≤log N at hv
  have hc:((10:ℝ)^30)^B≤A:=by
    calc
      _≤((2:ℝ)^100)^B:=pow_le_pow_left₀ (by positivity) (by norm_num) _
      _=_:=(pow_mul _ _ _).symm
  have hlog:log (compactMiddleScale N/2)=log N/(10:ℝ)^18-log 2:=by
    unfold compactMiddleScale
    rw [log_div (by positivity) (by norm_num),log_rpow hN]
    ring
  have hlog2:log 2≤1:=by linarith only [log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hden:A*10^6≤log (compactMiddleScale N/2):=by
    rw [hlog]
    norm_num at hv ⊢
    nlinarith only [hv,hA1,hlog2]
  have hden0:0<log (compactMiddleScale N/2):=lt_of_lt_of_le (by positivity) hden
  apply (div_le_iff₀ hden0).mpr
  norm_num at hc hden ⊢
  linarith only [hc,hden]

theorem compact_rosser_depth (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    compactRosserLevel N≤(compactMiddleScale N/2)^(10^18:ℕ):=by
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hv: (10:ℝ)^30≤log N:=(by norm_num:(10:ℝ)^30≤2^1000).trans
    (compact_peng_log_ge_thousand k N (by omega) hscale)
  unfold compactRosserLevel compactMiddleScale
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hN, log_pow,log_div (by positivity) (by norm_num),log_rpow hN]
  have hlog2:log 2≤1:=by linarith only [log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  norm_num at hv ⊢
  nlinarith only [hv,hlog2]

theorem compact_rosser_starting_scale (k:ℕ) (N:ℝ) (hk:26≤k)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N):
    2≤compactMiddleScale N/2 ∧ 2048≤log (⌊compactMiddleScale N/2⌋₊:ℝ):=by
  have hN:0<N:=lt_of_lt_of_le (by positivity) hscale
  have hv:(10:ℝ)^30≤log N:=(by norm_num:(10:ℝ)^30≤2^1000).trans
    (compact_peng_log_ge_thousand k N (by omega) hscale)
  let a:=compactMiddleScale N/2
  have ha:0<a:=by unfold a compactMiddleScale;positivity
  have hlog:log a=log N/(10:ℝ)^18-log 2:=by
    unfold a compactMiddleScale
    rw [log_div (by positivity) (by norm_num),log_rpow hN];ring
  have hlog2:log 2≤1:=by linarith only [log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have hbig:4096≤log a:=by rw [hlog];norm_num at hv ⊢;linarith only [hv,hlog2]
  have ha2:2≤a:=by linarith only [log_le_self ha.le,hbig]
  have hf:2≤⌊a⌋₊:=Nat.le_floor (by simpa using ha2)
  have hf0:0<(⌊a⌋₊:ℝ):=by exact_mod_cast (show 0<⌊a⌋₊ by omega)
  have hfa:a≤2*(⌊a⌋₊:ℝ):=by
    have h2:(2:ℝ)≤⌊a⌋₊:=by exact_mod_cast hf
    linarith only [Nat.lt_floor_add_one a,h2]
  have H:=log_le_log ha hfa
  rw [log_mul (by norm_num) hf0.ne'] at H
  exact ⟨ha2,by linarith only [hbig,H,hlog2]⟩

#print axioms compact_rosser_error_budget
#print axioms compact_rosser_depth
#print axioms compact_rosser_starting_scale
end
end Erdos287.CompactPole
