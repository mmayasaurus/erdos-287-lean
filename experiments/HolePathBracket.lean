import HoleInterpolation
import FiniteMassBracketing
namespace HoleInterpolation
def pathMass (a b h t : ℕ) : ℚ := mass a b h (t/h) (t%h)
theorem path_step (a b h t : ℕ) (hh : 0<h) (ht : t < (b-a-2*h)*h)
    (hab : a+2*h≤b) :
    pathMass a b h (t+1)-pathMass a b h t≤1/((a+1:ℚ)*(a+2)) := by
  have hs : t/h < b-a-2*h := (Nat.div_lt_iff_lt_mul hh).mpr ht
  have hk : t%h < h := Nat.mod_lt _ hh
  have hL : a+2*h+t/h+1≤b := by omega
  have he := Nat.div_add_mod t h
  have hstep := (mass_step_bound a b h (t/h) (t%h) hk hL).2
  by_cases hc : t%h+1=h
  · have hd : t+1=(t/h+1)*h := by nlinarith
    have hp : (t+1)/h=t/h+1 := by rw [hd,Nat.mul_div_cancel _ hh]
    have hm : (t+1)%h=0 := by rw [hd,Nat.mul_mod_left]
    unfold pathMass
    rw [hp,hm,←stage_mass]
    simpa only [hc] using hstep
  · have hlt : t%h+1<h := by omega
    have hd : t+1=h*(t/h)+(t%h+1) := by omega
    have hp : (t+1)/h=t/h := by
      rw [hd,Nat.mul_add_div hh,Nat.div_eq_of_lt hlt,Nat.add_zero]
    have hm : (t+1)%h=t%h+1 := by
      rw [hd,Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]
    unfold pathMass
    rwa [hp,hm]
theorem path_bracket (a b h : ℕ) (hh : 0<h) (hab : a+2*h≤b)
    (T : ℚ) (hlo : mass a b h 0 0≤T)
    (hhi : T≤mass a b h (b-a-2*h) 0) :
    ∃ t≤(b-a-2*h)*h,0≤T-pathMass a b h t ∧
      T-pathMass a b h t≤1/((a+1:ℚ)*(a+2)) := by
  apply discrete_bracket (pathMass a b h) ((b-a-2*h)*h) T
  · simpa [pathMass] using hlo
  · simpa [pathMass,Nat.mul_div_cancel _ hh,Nat.mul_mod_left] using hhi
  · intro k hk
    exact path_step a b h k hh hk hab
  · positivity
#print axioms path_step
#print axioms path_bracket
end HoleInterpolation

namespace HoleInterpolation
theorem path_valid (a b h t : ℕ) (hh : 0<h) (hab : a+2*h≤b)
    (ht : t≤(b-a-2*h)*h) :
    gapSafe (kept a b h (t/h) (t%h)) a b := by
  by_cases he : t=(b-a-2*h)*h
  · rw [he,Nat.mul_div_cancel _ hh,Nat.mul_mod_left]
    apply final_kept_gap
    omega
  · have hlt : t < (b-a-2*h)*h := by omega
    have hs := (Nat.div_lt_iff_lt_mul hh).mpr hlt
    have hk := Nat.mod_lt t hh
    exact kept_gap a b h _ _ (by omega) (by omega) (by omega)
/-- The bracketed path value belongs to a genuinely gap-valid mask. -/
theorem valid_path_bracket (a b h : ℕ) (hh : 0<h) (hab : a+2*h≤b)
    (T : ℚ) (hlo : mass a b h 0 0≤T) (hhi : T≤mass a b h (b-a-2*h) 0) :
    ∃ S : Finset ℕ,gapSafe S a b ∧
      0≤T-(∑ i∈S,(1:ℚ)/i) ∧ T-(∑ i∈S,(1:ℚ)/i)≤1/((a+1:ℚ)*(a+2)) := by
  obtain ⟨t,ht,hlo,hhi⟩ := path_bracket a b h hh hab T hlo hhi
  exact ⟨kept a b h (t/h) (t%h),path_valid a b h t hh hab ht,hlo,hhi⟩
#print axioms valid_path_bracket
end HoleInterpolation

namespace HoleInterpolation
theorem path_card (a b h t : ℕ) (hh : 0<h) (hab : a+2*h≤b)
    (ht : t≤(b-a-2*h)*h) :
    (kept a b h (t/h) (t%h)).card=b-a+1-h := by
  by_cases he : t=(b-a-2*h)*h
  · rw [he,Nat.mul_div_cancel _ hh,Nat.mul_mod_left]
    have hsub : block a h (b-a-2*h) 0⊆Finset.Icc a b := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      have hi := i.isLt
      apply Finset.mem_Icc.mpr
      unfold pos
      simp only [Nat.sub_zero]
      split <;> omega
    rw [kept,Finset.card_sdiff_of_subset hsub,block_card,Nat.card_Icc]
    omega
  · have hlt : t < (b-a-2*h)*h := by omega
    have hs := (Nat.div_lt_iff_lt_mul hh).mpr hlt
    have hk := Nat.mod_lt t hh
    exact kept_card a b h _ _ (by omega) (by omega)
/-- Explicit fixed-cardinality approximate target, with its witness drawn from
the one-phase (at most one internal defect) interpolation family. -/
theorem fixed_card_path_bracket (a b h : ℕ) (hh : 0<h) (hab : a+2*h≤b)
    (T : ℚ) (hlo : mass a b h 0 0≤T) (hhi : T≤mass a b h (b-a-2*h) 0) :
    ∃ t≤(b-a-2*h)*h,gapSafe (kept a b h (t/h) (t%h)) a b ∧
      (kept a b h (t/h) (t%h)).card=b-a+1-h ∧
      0≤T-pathMass a b h t ∧ T-pathMass a b h t≤1/((a+1:ℚ)*(a+2)) := by
  obtain ⟨t,ht,hlo,hhi⟩ := path_bracket a b h hh hab T hlo hhi
  exact ⟨t,ht,path_valid a b h t hh hab ht,path_card a b h t hh hab ht,hlo,hhi⟩
#print axioms fixed_card_path_bracket
end HoleInterpolation
