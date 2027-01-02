import CompactPengCompletionHeight
namespace Erdos287.CompactPole
noncomputable def compactRoundIndex (Y:ℝ) : ℕ := Nat.log 2 ⌊Y⌋₊

theorem compact_peng_round_log (Y:ℝ) (hY:1≤Y) :
    ((compactRoundIndex Y+1:ℕ):ℝ)≤1+2*Real.log Y := by
  have hn:⌊Y⌋₊≠0:=by
    have hh:1≤⌊Y⌋₊:=Nat.le_floor (by simpa only [Nat.cast_one] using hY)
    omega
  have hp:(2:ℝ)^compactRoundIndex Y≤Y:=by
    apply le_trans _ (Nat.floor_le (by linarith only [hY]:0≤Y))
    exact_mod_cast Nat.pow_log_le_self 2 hn
  have hl:=Real.log_le_log (pow_pos (by norm_num:0<(2:ℝ)) _) hp
  rw [Real.log_pow] at hl
  have hl2:(1/2:ℝ)≤Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hm:=mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (compactRoundIndex Y):0≤(compactRoundIndex Y:ℝ))
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [hm,hl]

theorem compact_peng_round_count (k:ℕ) (x Y:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hY:1≤Y) (hYX:Y≤x^10) :
    ((compactRoundIndex Y+1:ℕ):ℝ)≤x^(1/(10:ℝ)^18) := by
  have hl:=Real.log_le_log (by linarith only [hY]:0<Y) hYX
  rw [Real.log_pow] at hl
  norm_num at hl
  have hv:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv1:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  have hc:1+2*Real.log Y≤100*Real.log x:=by linarith only [hl,hv1]
  exact (compact_peng_round_log Y hY).trans (hc.trans (by
    simpa only [pow_one] using compact_peng_regular_polylog k 1 x hk (by norm_num) hx))

theorem compact_peng_completion_index (k:ℕ) (x e V C D:ℝ) (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (he0:0≤e) (he1:e≤1) (hV:1≤V) (hC:1≤C) (hD:1≤D)
    (hVX:V≤x^3) (hCX:C≤x^3) :
    ((compactRoundIndex (compactCompletionHeight e x V C D)+1:ℕ):ℝ)≤x^(1/(10:ℝ)^18) := by
  obtain ⟨hlo,hhi⟩:=compact_peng_completion_height k x e V C D hk hx he0 he1 hV hC hD hVX hCX
  exact compact_peng_round_count k x _ hk hx (by linarith only [hlo]) hhi
#print axioms compact_peng_completion_index
end Erdos287.CompactPole
