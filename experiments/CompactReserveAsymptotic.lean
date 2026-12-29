import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import CompactReservePNTCount
open scoped BigOperators Topology
open Filter Asymptotics
namespace Erdos287.FreeLayerLift.TopMenuFamily
set_option maxHeartbeats 0

theorem reserve_supply (L:ℕ):∃ B:ℕ,∀ p≥B,
    16≤(reserveMenu (ordinalPrimeReserve L) p).card ∧
    2*Real.log (2*(p:ℝ))≤((reserveMenu (ordinalPrimeReserve L) p).card:ℝ) ∧
    512*Real.log (2*(p:ℝ))*(p:ℝ)^2≤((reserveMenu (ordinalPrimeReserve L) p).card:ℝ)^3 := by
  obtain ⟨B,hB⟩:=reserve_interval_from_pnt L
  have ht:Tendsto (fun p:ℕ=>(p:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have he:∀ᶠ p:ℕ in atTop, 100000≤(p:ℝ)^(1/32:ℝ):=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp ht).eventually_ge_atTop _
  have hl:∀ᶠ p:ℕ in atTop, ‖Real.log (p:ℝ)‖≤(1:ℝ)/10*‖(p:ℝ)^(1/32:ℝ)‖:=
    ht.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/32)).bound (by norm_num))
  have hEv:∀ᶠ p:ℕ in atTop, B≤p ∧ 2≤p ∧ 100000≤(p:ℝ)^(1/32:ℝ) ∧
      ‖Real.log (p:ℝ)‖≤(1:ℝ)/10*‖(p:ℝ)^(1/32:ℝ)‖:=by
    filter_upwards [eventually_ge_atTop B,eventually_ge_atTop (2:ℕ),he,hl] with p h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  rw [eventually_atTop] at hEv
  obtain ⟨D,hD⟩:=hEv
  refine ⟨D,?_⟩
  intro p hp
  obtain ⟨hpB,hp2,hz,hlog⟩:=hD p hp
  let z:ℝ:=(p:ℝ)^(1/32:ℝ)
  let m:ℕ:=(reserveMenu (ordinalPrimeReserve L) p).card
  have hpR:(0:ℝ)<p:=by exact_mod_cast (show 0<p by omega)
  have hp2R:(2:ℝ)≤p:=by exact_mod_cast hp2
  have hz0:0<z:=by dsimp [z];positivity
  change 100000≤z at hz
  have hlog0:0≤Real.log (p:ℝ):=Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog0,Real.norm_of_nonneg (Real.rpow_nonneg hpR.le _)] at hlog
  change Real.log (p:ℝ)≤(1:ℝ)/10*z at hlog
  have hpz:(p:ℝ)=z^32:=by
    dsimp [z]
    rw [←Real.rpow_natCast,←Real.rpow_mul hpR.le]
    norm_num
  have hpquarter:(p:ℝ)^(1/4:ℝ)=z^8:=by
    dsimp [z]
    rw [←Real.rpow_natCast,←Real.rpow_mul hpR.le]
    norm_num
  have h:=hB p hpB
  change (p:ℝ)/10≤(m+2:ℝ)*(p:ℝ)^(1/4:ℝ)*Real.log p at h
  rw [hpquarter] at h
  have h1:=mul_le_mul_of_nonneg_left hlog (show 0≤(m+2:ℝ)*z^8 by positivity)
  conv_lhs at h => rw [hpz]
  have h2:z^32≤(m+2:ℝ)*z^9:=by nlinarith only [h,h1]
  have h3:z^23≤(m+2:ℝ):=by
    apply le_of_mul_le_mul_right _ (show 0<z^9 by positivity)
    nlinarith only [h2]
  have hz23: (1:ℝ)≤z^23:=one_le_pow₀ (by linarith)
  have hz23big: (100:ℝ)≤z^23:=by
    have hh:z^1≤z^23:=pow_le_pow_right₀ (by linarith) (by decide)
    simpa using (show (100:ℝ)≤z^1 by simpa using (show (100:ℝ)≤z by linarith)).trans hh
  have hm16:16≤m:=by
    have hh:(16:ℝ)≤m:=by linarith
    exact_mod_cast hh
  have hm:z^23/2≤(m:ℝ):=by linarith
  have hlog2:Real.log (2*(p:ℝ))≤z/5:=by
    rw [Real.log_mul (by norm_num) hpR.ne']
    have hb:Real.log 2≤Real.log (p:ℝ):=Real.log_le_log (by norm_num) hp2R
    linarith
  have hzpow:z≤z^23:=by
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤z by linarith) (show 1≤23 by decide)
  have hsmall:2*Real.log (2*(p:ℝ))≤m:=by linarith
  have hc:z^69/8≤(m:ℝ)^3:=by
    have hh:=pow_le_pow_left₀ (show 0≤z^23/2 by positivity) hm 3
    nlinarith only [hh]
  have hpow: z^65≤z^69:=pow_le_pow_right₀ (by linarith) (by decide)
  have hbig: (4096:ℝ)*z^65≤z^69:=by
    have hq:4096≤z^4:=by
      have hh:z^1≤z^4:=pow_le_pow_right₀ (by linarith) (by decide)
      simp at hh
      linarith
    have hh:=mul_le_mul_of_nonneg_right hq (show 0≤z^65 by positivity)
    nlinarith only [hh]
  have hh:=mul_le_mul_of_nonneg_right hlog2 (show 0≤(p:ℝ)^2 by positivity)
  have hh2:Real.log (2*(p:ℝ))*z^64≤z^65/5:=by
    have he:(p:ℝ)^2=z^64:=by rw [hpz];ring
    rw [he] at hh
    nlinarith only [hh]
  refine ⟨hm16,hsmall,?_⟩
  change 512*Real.log (2*(p:ℝ))*(p:ℝ)^2≤(m:ℝ)^3
  have he:(p:ℝ)^2=z^64:=by rw [hpz];ring
  rw [he]
  nlinarith only [hc,hbig,hh2,show 0≤z^65 by positivity]

#print axioms reserve_supply
end Erdos287.FreeLayerLift.TopMenuFamily
