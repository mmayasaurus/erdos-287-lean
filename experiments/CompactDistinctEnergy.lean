import TargetUnitInverseEnergy
import LogFourierBudget
import FourierEnergyCount
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Inverse residues are distinct. If a target is missing, Fourier
concentration forces many distinct centered representatives into a
short integer interval. -/
theorem inverse_missing_target_card (p:ℕ) [Fact p.Prime]
    (J:Finset ℕ) (U:ℕ) (r:ZMod p)
    (hJ:∀ j∈J,0<j∧j<p)
    (hsize:2*Real.log (2*(p:ℝ))≤(J.card:ℝ))
    (hU:2*Real.log (2*(p:ℝ))*(p:ℝ)^2≤(U:ℝ)^2*J.card)
    (hmissing:∀ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)≠r):
    J.card≤2*(2*U+1) := by
  classical
  have hp:0<p:=(Fact.out:Nat.Prime p).pos
  letI : NeZero p := ⟨hp.ne'⟩
  have hpR:(0:ℝ)<p:=by exact_mod_cast hp
  obtain ⟨hs,hd,hE⟩:=log_fourier_threshold p J.card hp hsize
  obtain ⟨t,ht,henergy,_⟩:=target_unit_low_energy_easy p J (fun j=>(j:ZMod p)⁻¹) p
    (Real.log (2*(p:ℝ))) (fun j hj=>by
      refine ⟨(hJ j hj).1,(hJ j hj).2.le,?_⟩
      apply mul_inv_cancel₀
      intro hz
      have hdiv: p∣j:=(ZMod.natCast_eq_zero_iff _ _).mp hz
      exact (not_le_of_gt (hJ j hj).2) (Nat.le_of_dvd (hJ j hj).1 hdiv)) r hmissing hs hd
  let a:=fun j:ℕ=>(t*(j:ZMod p)⁻¹).valMinAbs
  have hscale : ∑ j∈J,(a j:ℝ)^2≤Real.log (2*(p:ℝ))*(p:ℝ)^2 := by
    have he : ∑ j∈J,((a j:ℝ)/p)^2=(∑ j∈J,(a j:ℝ)^2)/(p:ℝ)^2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j hj=>by ring)
    change (∑ j∈J,((a j:ℝ)/p)^2)<Real.log (2*(p:ℝ)) at henergy
    rw [he] at henergy
    exact ((div_lt_iff₀ (by positivity)).mp henergy).le
  have hne:J.Nonempty:=by
    apply Finset.card_pos.mp
    have hp1:(1:ℝ)≤p:=by exact_mod_cast hp
    have hlog:=Real.log_pos (show (1:ℝ)<2*(p:ℝ) by linarith)
    by_contra! h
    have hc:J.card=0:=by omega
    rw [hc,Nat.cast_zero] at hsize
    linarith
  let C:=J.filter (fun j=>(a j:ℝ)^2≤2*(Real.log (2*(p:ℝ))*(p:ℝ)^2)/J.card)
  have hC:J.card≤2*C.card:=energy_half_small J (fun j=>(a j:ℝ)) _ (by positivity) hne hscale
  have hNc:(0:ℝ)<J.card:=by exact_mod_cast Finset.card_pos.mpr hne
  have hsub:C.image a⊆Finset.Icc (-(U:ℤ)) (U:ℤ):=by
    intro z hz
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hz
    have h1: (a j:ℝ)^2≤2*(Real.log (2*(p:ℝ))*(p:ℝ)^2)/J.card:=(Finset.mem_filter.mp hj).2
    have h2:= (le_div_iff₀ hNc).mp h1
    have hs:(a j:ℝ)^2≤(U:ℝ)^2:=by
      by_contra! hh
      have hm:=mul_lt_mul_of_pos_right hh hNc
      nlinarith only [h2,hU,hm]
    have ha:|(a j:ℝ)|≤U:=(sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs];exact hs)
    exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast ha))
  have hinj: Set.InjOn a (↑C:Set ℕ):=by
    intro i hi j hj h
    have hi':=hJ i (Finset.mem_filter.mp hi).1
    have hj':=hJ j (Finset.mem_filter.mp hj).1
    have h1:t*(i:ZMod p)⁻¹=t*(j:ZMod p)⁻¹:=ZMod.valMinAbs_inj.mp h
    have h2:(i:ZMod p)⁻¹=(j:ZMod p)⁻¹:=mul_left_cancel₀ ht h1
    have h3:(i:ZMod p)=(j:ZMod p):=inv_injective h2
    have h4:= (ZMod.natCast_eq_natCast_iff' i j p).mp h3
    simpa [Nat.mod_eq_of_lt hi'.2,Nat.mod_eq_of_lt hj'.2] using h4
  have hcard : C.card≤2*U+1 := by
    calc
      _=(C.image a).card:=(Finset.card_image_of_injOn hinj).symm
      _≤(Finset.Icc (-(U:ℤ)) (U:ℤ)).card:=Finset.card_le_card hsub
      _=_:=by rw [Int.card_Icc];omega
  omega

#print axioms inverse_missing_target_card
end Erdos287.FreeLayerLift
