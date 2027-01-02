import CompactPengDivisorLoss
import CompactPengBlockFactor
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 50000
/-- A uniform effective divisor envelope on the actual product range
of Peng's classical block estimate (cf. CorrectedBound/ClassicalBlock.lean).
No divisor-envelope hypothesis is needed for this numerical step. -/
theorem compact_peng_actual_block_divisor (k:ℕ) (x U V:ℝ)
    (hk:1000≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hU:1≤U) (hV:1≤V) (hUX:U≤x^3) (hVX:V≤x^3) :
    ∀ l:ℕ+, U*V≤(l:ℝ) → (l:ℝ)≤4*(U*V) →
      ((l:ℕ).divisors.card:ℝ)≤x^(1/(10:ℝ)^18) := by
  intro l hl hL
  have hx2:2≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hx0:0<x:=by linarith only [hx2]
  have hx1:1≤x:=by linarith only [hx2]
  have hx3:x≤x^3:=by nlinarith only [hx1, sq_nonneg (x-1), pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hx1 2, mul_nonneg (by linarith only [hx1]:0≤x-1) (sq_nonneg x)]
  have hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x^3:=hx.trans hx3
  have hUV:U*V≤x^6:=by
    convert mul_le_mul hUX hVX (by linarith only [hV]:0≤V) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hx36:(4:ℝ)≤x^3:=(by norm_num:(4:ℝ)≤2^3).trans (pow_le_pow_left₀ (by norm_num) hx2 3)
  have hn:(l:ℝ)≤(x^3)^3:=by
    calc
      _≤4*(U*V):=hL
      _≤x^3*x^6:=mul_le_mul hx36 hUV (mul_nonneg (by linarith only [hU]) (by linarith only [hV])) (pow_nonneg hx0.le 3)
      _=_:=by ring
  let r:ℕ:=12*10^18
  have hr:0<r:=by dsimp [r];norm_num
  have hrk:r≤k^8:=(by dsimp [r];norm_num : r≤1000^8).trans (Nat.pow_le_pow_left hk 8)
  have hb:=compact_peng_divisor_card k (l:ℕ) r (x^3) (by omega) hscale l.pos (by exact_mod_cast hn) hr hrk
  rw [←Real.rpow_natCast x 3,←Real.rpow_mul hx0.le] at hb
  have hE:((3:ℕ):ℝ)*(4/(r:ℝ))=1/(10:ℝ)^18:=by norm_num [r]
  rw [hE] at hb
  exact hb
#print axioms compact_peng_actual_block_divisor
end Erdos287.CompactPole
