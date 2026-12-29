import CompactCubeEnergy
import CompactDescendingUnconditional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open scoped BigOperators Topology
open Filter Asymptotics
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def denseTopMenu (p:ℕ):Finset ℕ :=
  (Finset.Icc ((49*p+399)/400) (45*p/100)).image (fun j=>2*j)

theorem denseTop_props (p:ℕ) (hp:13≤p):
    ∀ k∈denseTopMenu p,Even k ∧ 49*p≤200*k ∧ 100*k≤90*p ∧
      (∀ q:ℕ,q.Prime→p≤q→¬q∣k) ∧ 0<k ∧ k<p := by
  intro k hk
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hl,hh⟩:=Finset.mem_Icc.mp hj
  refine ⟨⟨j,by omega⟩,by omega,by omega,?_,by omega,by omega⟩
  intro q hq hpq hd
  have hz:=Nat.le_of_dvd (show 0<2*j by omega) hd
  omega

theorem denseTop_card (p:ℕ):
    (denseTopMenu p).card=45*p/100+1-(49*p+399)/400 := by
  unfold denseTopMenu
  rw [Finset.card_image_of_injOn]
  · exact Nat.card_Icc _ _
  · intro a ha b hb h
    change 2*a=2*b at h
    omega

theorem denseTop_card_lower (p:ℕ) (hp:100≤p):p≤4*(denseTopMenu p).card := by
  rw [denseTop_card]
  omega

theorem denseTop_full_eventually : ∃ B:ℕ,∀ p≥B,∀ hp:p.Prime,
    ∀ r:ZMod p,∃ T⊆denseTopMenu p,(∑ k∈T,(k:ZMod p)⁻¹)=r := by
  have ht:Tendsto (fun p:ℕ=>(p:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hlog:∀ᶠ x:ℝ in atTop, ‖Real.log x‖≤(1:ℝ)/65536*‖x^(1:ℝ)‖:=
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound (by norm_num)
  have hEv:∀ᶠ p:ℕ in atTop, 100≤p ∧ ‖Real.log (2*(p:ℝ))‖≤(1:ℝ)/65536*‖(2*(p:ℝ))^(1:ℝ)‖:=by
    filter_upwards [eventually_ge_atTop (100:ℕ),(ht.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hlog] with p hp h
    exact ⟨hp,h⟩
  rw [eventually_atTop] at hEv
  obtain ⟨B,hB⟩:=hEv
  refine ⟨B,?_⟩
  intro p hp hprime
  obtain ⟨hp100,hlog⟩:=hB p hp
  have hpR:(100:ℝ)≤p:=by exact_mod_cast hp100
  have hp0:(0:ℝ)≤p:=by positivity
  have hlog0:0≤Real.log (2*(p:ℝ)):=Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hlog0,Real.rpow_one,Real.norm_of_nonneg (by positivity)] at hlog
  let J:=denseTopMenu p
  have hc:p≤4*J.card:=denseTop_card_lower p hp100
  have hcR:(p:ℝ)≤4*(J.card:ℝ):=by exact_mod_cast hc
  have h16:16≤J.card:=by omega
  have hlog':2*Real.log (2*(p:ℝ))≤(J.card:ℝ):=by linarith
  have hcube:(p:ℝ)^3≤64*(J.card:ℝ)^3:=by
    have h:=pow_le_pow_left₀ hp0 hcR 3
    nlinarith only [h]
  have hh:=mul_le_mul_of_nonneg_right hlog (sq_nonneg (p:ℝ))
  letI : Fact p.Prime:=⟨hprime⟩
  exact inverse_full_cube p J (fun k hk=>
    ⟨(denseTop_props p (by omega) k hk).2.2.2.2.1,(denseTop_props p (by omega) k hk).2.2.2.2.2⟩)
    h16 hlog' (by nlinarith only [hcube,hh])

#print axioms denseTop_full_eventually
end Erdos287.FreeLayerLift
