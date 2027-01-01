import XingUniformGrowingBandSupply
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Asymptotics
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If the number of dyadic bands grows no faster than the logarithm
of the logarithm of M, the short-row and prime-size conditions
follow uniformly. The grid cutoff is the only arithmetic condition. -/
theorem xing_uniform_growing_band_conditions :
    ∃ B:ℕ,∀ M≥B,∀ N K Y a:ℕ,
      0<a→2*a≤M→
      (128:ℝ)*2^N≤Real.log (M:ℝ)→
      (Y:ℝ)≤(M:ℝ)/(16*2^N)→
      (∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      ∃ F⊆Finset.Icc a M,
        (N:ℝ)*(M:ℝ)/64≤(F.card:ℝ)*Real.log M ∧
        (∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤8*2^N∧0<8*2^N∧
          7*((8*2^N:ℕ):ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n) := by
  obtain ⟨B,hB⟩:=xing_uniform_growing_band_supply
  have hev:∀ᶠ x:ℝ in atTop, Real.log x*Real.log x<x ∧
      (B+144:ℝ)*Real.log x<x := by
    have hlog: (fun x:ℝ=>Real.log x*Real.log x)=o[atTop](fun x:ℝ=>x):=by
      have h:=isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1/2)
      have h2:=h.mul h
      apply h2.congr' (Filter.EventuallyEq.rfl)
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      rw [←Real.rpow_add hx];norm_num
    have h1:=hlog.bound (show (0:ℝ)<1/2 by norm_num)
    have h2:=(Real.isLittleO_log_id_atTop.const_mul_left (B+144:ℝ)).bound (show (0:ℝ)<1/2 by norm_num)
    filter_upwards [h1,h2,eventually_gt_atTop (1:ℝ)] with x h1 h2 hx
    have hl:0≤Real.log x:=Real.log_nonneg hx.le
    rw [Real.norm_of_nonneg (mul_nonneg hl hl),Real.norm_of_nonneg (by linarith : 0≤x)] at h1
    simp only [id_eq] at h2
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity : 0≤(B+144:ℝ)) hl),Real.norm_of_nonneg (by linarith : 0≤x)] at h2
    exact ⟨by linarith,by linarith⟩
  obtain ⟨D,hD⟩:=eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max D 2,?_⟩
  intro M hM N K Y a ha haM hN hY hK
  have hM2:2≤M:=(le_max_right _ _).trans hM
  have hMpos:(0:ℝ)<M:=by positivity
  have hlog:0<Real.log (M:ℝ):=Real.log_pos (by exact_mod_cast (show 1<M by omega))
  obtain ⟨hsq,hlin⟩:=hD M ((le_max_left _ _).trans hM)
  have hpow:∀ i<N,(2:ℝ)^i≤(2:ℝ)^N:=fun i hi=>by exact_mod_cast Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hi.le
  have hscale (i:ℕ) (hi:i<N):(128:ℝ)*2^i≤Real.log (M:ℝ):=(mul_le_mul_of_nonneg_left (hpow i hi) (by norm_num)).trans hN
  have hsize:∀ i<N,144*2^i≤M:=by
    intro i hi
    have hh:=hscale i hi
    have he:144*(2:ℝ)^i≤M:=by nlinarith [mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤144/128 by norm_num)]
    exact_mod_cast he
  have hBsize:∀ i<N,B≤4*(M/(16*2^i)):=by
    intro i hi
    have hm:(16*(2:ℝ)^i)*(B+1)≤M:=by
      nlinarith [mul_le_mul_of_nonneg_right (hscale i hi) (show (0:ℝ)≤B+1 by positivity)]
    have hm':16*2^i*(B+1)≤M:=by exact_mod_cast hm
    have hb:B+1≤M/(16*2^i):=(Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa [Nat.mul_comm] using hm')
    omega
  have hrow:∀ i<N,∀ p:ℕ,p.Prime→3*(M/(16*2^i))<p→p≤4*(M/(16*2^i))→
      ¬p∣K∧M/p≤8*2^N∧7*((8*2^N:ℕ):ℝ)<Real.log (p:ℝ)∧8*2^N<p:=by
    intro i hi p hpr hl hu
    let d:ℕ:=2^i
    let W:=M/(16*d)
    have hd:0<d:=by dsimp [d];positivity
    have hW:8≤W:=by
      apply (Nat.le_div_iff_mul_le (by positivity : 0<16*d)).mpr
      have hh:=hsize i hi
      dsimp [d] at *
      omega
    have hlo:M<16*d*(W+1):=by
      have h:=Nat.mod_lt M (show 0<16*d by positivity)
      have he:=Nat.div_add_mod M (16*d)
      change 16*d*W+M%(16*d)=M at he
      nlinarith
    change 3*W<p at hl
    have hp:M<8*d*p:=by
      have h:=Nat.mul_le_mul_left (d) (show 8*(3*W)≥16*(W+1) by omega)
      nlinarith [Nat.mul_lt_mul_of_pos_left hl (show 0<8*d by positivity)]
    have hdN:d≤2^N:=Nat.pow_le_pow_right (by decide) hi.le
    have hpN:M<8*2^N*p:=hp.trans_le (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 8 hdN))
    have hpY:Y<p:=by
      have he:(M:ℝ)<(8*(2:ℝ)^N)*p:=by exact_mod_cast hpN
      have h0:(0:ℝ)<(2:ℝ)^N:=by positivity
      have h':(Y:ℝ)*(16*(2:ℝ)^N)≤M:=(le_div_iff₀ (by positivity)).mp hY
      exact_mod_cast (show (Y:ℝ)<p by nlinarith)
    have hratio:(8*(2:ℝ)^N)≤Real.log M/16:=by linarith
    have hpR:(M:ℝ)<(8*(2:ℝ)^N)*p:=by exact_mod_cast hpN
    have hlogR:Real.log M< p:=by
      have h:=mul_le_mul_of_nonneg_right hratio (show (0:ℝ)≤p by positivity)
      nlinarith
    have hpSq:(M:ℝ)<(p:ℝ)^2:=by
      have hpos:(0:ℝ)<p:=by exact_mod_cast hpr.pos
      have h:=mul_lt_mul_of_pos_right (show (8*(2:ℝ)^N)<p by linarith) hpos
      nlinarith
    have hlogp:Real.log M<2*Real.log (p:ℝ):=by
      have hh:=Real.log_lt_log hMpos hpSq
      rwa [Real.log_pow,show (2:ℕ)=2 by rfl,Nat.cast_ofNat] at hh
    have hHlt:(8*(2:ℝ)^N)<p:=by linarith
    refine ⟨hK p hpr hpY,?_,?_,?_⟩
    · exact ((Nat.div_lt_iff_lt_mul hpr.pos).mpr (by simpa [Nat.mul_comm] using hpN)).le
    · push_cast
      linarith
    · exact_mod_cast hHlt
  exact hB M N K a ha haM hBsize hsize hrow
#print axioms xing_uniform_growing_band_conditions
end
end Erdos287
