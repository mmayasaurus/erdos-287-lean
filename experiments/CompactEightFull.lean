import CompactEightMenu
open scoped BigOperators Topology
open Filter Asymptotics
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem eight_menu_full_eventually : ∃ B:ℕ,1000≤B∧∀ p≥B,∀ hp:p.Prime,∀ r:ℕ,0<r→
    ∀ x:ZMod p,∃ T⊆eightMenu p r,(∑ k∈T,(k:ZMod p)⁻¹)=x := by
  have ht:Tendsto (fun p:ℕ=>(p:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hlog:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1:ℝ)/2097152*‖x^(1:ℝ)‖:=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound (by norm_num)
  have hEv:∀ᶠ p:ℕ in atTop, 1000≤p ∧ ‖Real.log (2*(p:ℝ))‖≤(1:ℝ)/2097152*‖(2*(p:ℝ))^(1:ℝ)‖:=by
    filter_upwards [eventually_ge_atTop (1000:ℕ),(ht.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hlog] with p hp h
    exact ⟨hp,h⟩
  rw [eventually_atTop] at hEv
  obtain ⟨B,hB⟩:=hEv
  refine ⟨max B 1000,le_max_right _ _,?_⟩
  intro p hp hprime r hr x
  obtain ⟨hp100,hlog⟩:=hB p ((le_max_left _ _).trans hp)
  have hpR:(1000:ℝ)≤p:=by exact_mod_cast hp100
  have hp0:(0:ℝ)≤p:=by positivity
  have hlog0:0≤Real.log (2*(p:ℝ)):=Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog0,Real.rpow_one,Real.norm_of_nonneg (by positivity)] at hlog
  let J:=eightIndex p r
  have hc:p≤12*J.card:=(eight_index_props p r hp100 hr).2.1
  have hcR:(p:ℝ)≤12*(J.card:ℝ):=by exact_mod_cast hc
  have h16:16≤J.card:=by omega
  have hlog':2*Real.log (2*(p:ℝ))≤(J.card:ℝ):=by linarith
  have hcube:(p:ℝ)^3≤1728*(J.card:ℝ)^3:=by
    have h:=pow_le_pow_left₀ hp0 hcR 3
    nlinarith only [h]
  have hh:=mul_le_mul_of_nonneg_right hlog (sq_nonneg (p:ℝ))
  letI : Fact p.Prime:=⟨hprime⟩
  have hfull:=inverse_full_cube p J (eight_index_props p r hp100 hr).1 h16 hlog' (by nlinarith only [hcube,hh])
  let t:=8*eightTag p r
  have htpos:0<t:=by dsimp [t,eightTag];positivity
  have htnd:¬p∣t:=by
    intro h
    rcases hprime.dvd_mul.mp h with h|h
    · have :=Nat.le_of_dvd (by decide:0<8) h
      omega
    · have hd:p∣3:=hprime.dvd_of_dvd_pow h
      have :=Nat.le_of_dvd (by decide:0<3) hd
      omega
  have hf:=scaled_menu_full p hprime J t htpos htnd hfull
  -- the scaled menu uses k*t; the definition uses t*k.
  simpa [eightMenu,J,t,Nat.mul_comm] using hf x

#print axioms eight_menu_full_eventually
end Erdos287.FreeLayerLift
