module
public import AnchorSuperlinear
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Any fixed multiple of 1/b is eventually too small a reciprocal-mass
margin from either fixed-cardinality extremum. -/
theorem eventually_mass_margins (C : Nat) :
    ∃ B : Nat,∀ a b : Nat,B ≤ b→∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      (C:ℚ)/(b:ℚ)<1-sizeMinMass a b (a::ys).length ∧
      (C:ℚ)/(b:ℚ)<sizeMaxMass a b (a::ys).length-1 := by
  obtain ⟨B1,hB1⟩ := eventually_min_mass_displacement_superlinear C
  obtain ⟨B2,hB2⟩ := eventually_max_mass_displacement_superlinear C
  refine ⟨max (max B1 B2) 3,?_⟩
  intro a b hb ys h hm
  have hb3 : 3 ≤ b := (le_max_right _ _).trans hb
  have hp : ∀ d ∈ a::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have ha := hp a (by simp)
  have hg := h.2.2.1
  have he := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hspan := gap_index_distance (a::ys) hg 0 ys.length (by omega) (by simp)
  rw [hlast] at hspan
  simp only [List.getElem_cons_zero] at hspan
  let t := b-a-ys.length
  let u := a+2*ys.length-b
  have htr : b=a+ys.length+t := by dsimp [t];omega
  have hur : b+u=a+2*ys.length := by dsimp [u];omega
  have hlow := hB1 a b ((le_max_left B1 B2).trans ((le_max_left _ _).trans hb)) ys h hm t (by dsimp [t];omega) htr
  have hhigh := hB2 a b ((le_max_right B1 B2).trans ((le_max_left _ _).trans hb)) ys h hm u (by dsimp [u];omega) hur
  have h1 := anchor_min_displacement_budget a b ys ha hp hg hm
  have h2 := anchor_max_displacement_budget a b ys ha hp hg hm
  rw [he,←Nat.cast_sum] at h1 h2
  have hbq : (0:ℚ)<b := by exact_mod_cast (show 0<b by omega)
  have hb1 : (0:ℚ)<((b-1:Nat):ℚ) := by exact_mod_cast (show 0<b-1 by omega)
  have hb2 : (0:ℚ)<((b-2:Nat):ℚ) := by exact_mod_cast (show 0<b-2 by omega)
  have hD := mul_pos hb1 hb2
  have hDle : ((b-1:Nat):ℚ)*((b-2:Nat):ℚ)  ≤  (b:ℚ)*b := by
    exact mul_le_mul (by exact_mod_cast (show b-1 ≤ b by omega)) (by exact_mod_cast (show b-2 ≤ b by omega)) hb2.le hbq.le
  have hlowq : (C:ℚ)*b < ((∑ i : Fin (a::ys).length,(sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat)):ℚ) := by exact_mod_cast hlow
  have hhighq : (C:ℚ)*b < ((∑ i : Fin (a::ys).length,((a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val:Nat)):ℚ) := by exact_mod_cast hhigh
  rw [←Nat.cast_sum] at hlowq hhighq
  have hcommon : (C:ℚ)/b ≤ ((C:ℚ)*b)/(((b-1:Nat):ℚ)*((b-2:Nat):ℚ)) := by
    apply (div_le_div_iff₀ hbq hD).mpr
    nlinarith [mul_le_mul_of_nonneg_left hDle (show (0:ℚ) ≤ C by positivity)]
  constructor
  · have hx := (div_lt_div_iff_of_pos_right hD).mpr hlowq
    linarith
  · have hx := (div_lt_div_iff_of_pos_right hD).mpr hhighq
    linarith
#print axioms eventually_mass_margins
end Erdos287
