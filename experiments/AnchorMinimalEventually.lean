module
public import AnchorMaximalEventually
public import AnchorMaxIncrement
public import AnchorMaxDisplacement
public import AnchorMaxDisplacementPeak
public import AnchorMaxPrefixOmissions
public import AnchorMaxOppositeSuffix
public import AnchorPrimeMiddleBand
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem min_count_displacement (a b : Nat) (ys : List Nat)
    (ha : 0<a) (hp : ∀ d ∈ a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (he : unitSum (a::ys)=1)
    (t : Nat) (ht : 2 ≤ t) (htn : t ≤ ys.length) (hr : b+t=a+2*ys.length)
    (hprev : sizeMaxMass a b ys.length<1) :
    (∑ i : Fin (a::ys).length, ((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat)) *
      (a+t-1) < (b-1)*(b-2) := by
  have hs := minimal_card_mass_surplus a b ys.length (t-1) (by omega) (by omega) (by omega) (by omega) hprev
  have hs' : sizeMaxMass a b (a::ys).length-1<1/((a+t-1:Nat):ℚ) := by
    simp only [List.length_cons]
    have heq : a+(t-1)=a+t-1 := by omega
    rwa [heq] at hs
  have hbud := anchor_max_displacement_budget a b ys ha hp hg hm
  rw [he,←Nat.cast_sum] at hbud
  let K := ∑ i : Fin (a::ys).length, ((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat)
  change 1+(K:ℚ)/(((b-1:Nat):ℚ)*((b-2:Nat):ℚ)) ≤ sizeMaxMass a b (a::ys).length at hbud
  have hb1 : 0<b-1 := by omega
  have hb2 : 0<b-2 := by omega
  have hc : 0<a+t-1 := by omega
  have hD : (0:ℚ)<((b-1:Nat):ℚ)*((b-2:Nat):ℚ) := by positivity
  have hcq : (0:ℚ)<((a+t-1:Nat):ℚ) := by exact_mod_cast hc
  have hdiv : (K:ℚ)/(((b-1:Nat):ℚ)*((b-2:Nat):ℚ))<1/((a+t-1:Nat):ℚ) := by linarith
  have hh := (div_lt_div_iff₀ hD hcq).mp hdiv
  have hh' : (K:ℚ)*((a+t-1:Nat):ℚ)<((b-1:Nat):ℚ)*((b-2:Nat):ℚ) := by simpa using hh
  exact_mod_cast hh'

theorem eventually_minimal_cardinality_excluded :
    ∃ B : Nat,∀ a b : Nat, B ≤ b → ∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      (∀ t : Nat, 2 ≤ t → t ≤ ys.length → b+t=a+2*ys.length →
          sizeMaxMass a b ys.length<1 → False) := by
  classical
  obtain ⟨B1,hB1⟩ := eventually_forbidden_blocks 2000
  obtain ⟨B2,hB2⟩ := eventually_forbidden_middle 2000
  refine ⟨max (max B1 B2) 200000,?_⟩
  intro a b hb ys h hm t ht htn hr hprev
  have hb0 : 200000 ≤ b := le_trans (le_max_right _ _) hb
  have hb1 : B1 ≤ b := (le_max_left B1 B2).trans ((le_max_left _ _).trans hb)
  have hb2 : B2 ≤ b := (le_max_right B1 B2).trans ((le_max_left _ _).trans hb)
  have hp : ∀ d ∈ a::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := hp a (by simp)
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  obtain ⟨hlo,hhi⟩ := counterexample_endpoint_bounds a b ys h hm
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d ∈ a::ys,d ≤ b := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  let p := a+t
  let K := ∑ i : Fin (a::ys).length,((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat)
  have hkprod : K*(p-1)<(b-1)*(b-2) := min_count_displacement a b ys ha hp hg hm he t ht htn hr hprev
  have hk : K<8*b := by
    by_contra hh
    have hpp : b ≤ 8*(p-1) := by dsimp [p];omega
    have hKK : 8*b ≤ K := by omega
    have h1 := Nat.mul_le_mul hKK (le_refl (p-1))
    have h2 := Nat.mul_le_mul_left b hpp
    have h3 : (b-1)*(b-2) ≤ b*b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  by_cases hpc : 3*p ≤ 2*b
  · obtain ⟨S,hSc,hS,hdis⟩ := hB1 b hb1 (a::ys) h hmax
    let i := t+b/100
    have hi : t ≤ i := by dsimp [i];omega
    have hiLen : i ≤ ys.length := by dsimp [i,p] at *;omega
    let H := (a::ys)[t]'(by simp;omega)-(a+t)
    have hH : H*H ≤ 2*K := max_displacement_peak_square a b ys hg t htn hr
    have hsmall : 100*H<b := by
      by_contra hh
      have hbig : b ≤ 100*H := by omega
      have h1 := Nat.mul_le_mul hbig hbig
      have h2 : 2*K<16*b := by omega
      have h3 : 200000*b ≤ b*b := Nat.mul_le_mul_right b hb0
      nlinarith
    have hdist := gap_index_distance (a::ys) hg t i hi (by simp;omega)
    have hxi : 10*(a::ys)[i]'(by simp;omega)<7*b := by dsimp [p,i,H] at *;omega
    have hS' : ∀ u ∈ S, (a::ys)[i]'(by simp;omega)<u.1 ∧ u.1<u.2 ∧ (u.2-u.1)%2=1 ∧ u.2<b ∧ u.1∉a::ys ∧ u.2∉a::ys := by
      intro u hu
      obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hS u hu
      exact ⟨by omega,h2,h4,by omega,h5,h6⟩
    have hbnd := max_opposite_omission_suffix_budget a b ys hg hm t htn hr i hi hiLen S hS' hdis
    rw [hSc] at hbnd
    change (i+1-t)*2000 ≤ K at hbnd
    dsimp [i] at hbnd
    omega
  · obtain ⟨O,hOc,hO⟩ := hB2 b hb2 (a::ys) h hmax
    let i := 3*b/5+1-a
    have hi : i ≤ t := by dsimp [i,p] at *;omega
    let ix : Fin (a::ys).length := ⟨i,by simp;omega⟩
    have hfi : sizeExtreme true a b (a::ys).length ix.val=3*b/5+1 := by
      simp [sizeExtreme,ix,i]
      dsimp [p] at hpc
      omega
    have hO' : ∀ d ∈ O,a ≤ d ∧ d<sizeExtreme true a b (a::ys).length ix.val ∧ d∉a::ys := by
      intro d hd
      obtain ⟨h1,h2,h3⟩ := hO d hd
      rw [hfi]
      exact ⟨by omega,by omega,h3⟩
    have hbnd := max_prefix_forbidden_budget a b ys hg t htn hr ix hi O hO'
    rw [hOc] at hbnd
    change (t+1-i)*2000 ≤ K at hbnd
    dsimp [i,p] at *
    omega
#print axioms min_count_displacement
#print axioms eventually_minimal_cardinality_excluded
end Erdos287
