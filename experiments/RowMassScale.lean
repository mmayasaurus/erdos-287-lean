module
public import UniformForced449
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
theorem unitSum_scale (cs : List Nat) (H : Nat) (hH : 0<H)
    (hp : ∀ c∈cs,0<c) :
    unitSum (cs.map (fun c=>H*c)) = unitSum cs / (H:ℚ) := by
  induction cs with
  | nil => simp [unitSum]
  | cons c cs ih =>
    have hc : (0:ℚ)<c := by exact_mod_cast hp c (by simp)
    have hHq : (0:ℚ)<H := by exact_mod_cast hH
    have ht := ih (fun c h=>hp c (by simp [h]))
    simp only [List.map_cons,unitSum,List.sum_cons,Nat.cast_mul] at *
    rw [ht,add_div]
    congr 1
    rw [div_div,mul_comm]

theorem row_mass_from_integer_bound (cs : List Nat) (A H U : Nat)
    (hA : 0<A) (hH : 0<H) (hp : ∀ c∈cs,0<c)
    (hd : ∀ c∈cs,c∣A) (hb : (cs.map (fun c=>A/c)).sum≤U) :
    unitSum (cs.map (fun c=>H*c)) ≤ (U:ℚ)/((A:ℚ)*(H:ℚ)) := by
  rw [unitSum_scale cs H hH hp,unitSum_of_common_multiple cs A hA hp hd]
  have hAq : (0:ℚ)<A := by exact_mod_cast hA
  have hHq : (0:ℚ)<H := by exact_mod_cast hH
  rw [Rat.divInt_eq_div]
  push_cast
  change ((↑((cs.map fun c=>A/c).sum):ℚ)/(A:ℚ))/(H:ℚ) ≤ _
  rw [div_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity)
#print axioms row_mass_from_integer_bound
end Erdos287

namespace Erdos287
/-- Actual weighted contribution at every 449-power scale. -/
theorem scale449_two_marks_mass (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,449^(t+1)≤d) (hhi : ∀ d∈xs,d<37*449^(t+1))
    (h28 : 449^(t+1)*28∈xs) (h32 : 449^(t+1)*32∈xs) :
    unitSum (xs.filter (fun d=>decide (449^(t+1)∣d))) ≤
      (582529177250999:ℚ)/(144403552893600*(449^(t+1):Nat)) := by
  let H := 449^(t+1)
  let cs := quotientRow xs H
  have hH : 0<H := Nat.pow_pos (by decide)
  have hs := quotientRow_sublist xs H 1 36 hH hg (by simpa [H] using hlo) hhi
  have hcs : ∀ c∈cs,0<c := by
    intro c hc
    have hh := List.mem_range'_1.mp (hs.subset hc)
    omega
  have hd : ∀ c∈cs,c∣144403552893600 := fun c hc=>
    (show ∀ c∈List.range' 1 36,c∣144403552893600 by decide +kernel) c (hs.subset hc)
  have h := row_mass_from_integer_bound cs 144403552893600 H 582529177250999
    (by decide) hH hcs hd (scale449_two_marks xs t hg hpos he hlo hhi h28 h32)
  have heq : cs.map (fun c=>H*c)=xs.filter (fun d=>decide (H∣d)) := by
    unfold cs quotientRow
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (xs.filter (fun d=>decide (H∣d)))]
    apply List.map_congr_left
    intro d hd
    have hdiv : H∣d := of_decide_eq_true (List.mem_filter.mp hd).2
    simpa [Function.comp_def,Nat.mul_comm] using Nat.div_mul_cancel hdiv
  rw [heq] at h
  simpa [H,Nat.cast_mul] using h
#print axioms scale449_two_marks_mass
end Erdos287
