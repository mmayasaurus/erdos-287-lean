module
public import AnchorMassSuperlinear
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- A block of J successive feasible increases in cardinality increases
minimum mass by at most J/a. -/
theorem min_mass_increment_bound (a b n j : Nat)
    (ha : 0<a) (hn : 0<n) (hlo : a+n+j-1  ≤  b) (hhi : b  ≤  a+2*(n-1)) :
    sizeMinMass a b (n+j)   ≤   sizeMinMass a b n+(j:ℚ)/(a:ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (by omega)
    let t := b-a-(n+j-1)
    have ht : 0<t := by dsimp [t];omega
    have htn : t<n+j := by dsimp [t];omega
    have hr : b=a+(n+j-1)+t := by dsimp [t];omega
    have hinc := min_mass_card_increment a b (n+j) t (by omega) ht htn hr
    have ha' : (0:ℚ)<a := by exact_mod_cast ha
    have hterm : 1/((a+2*t-1:Nat):ℚ)  ≤  1/(a:ℚ) := by
      exact one_div_le_one_div_of_le ha' (by exact_mod_cast (show a  ≤  a+2*t-1 by omega))
    rw [show n+(j+1)=n+j+1 by omega,hinc]
    rw [Nat.cast_succ,add_div]
    linarith

/-- A block of J successive feasible increases in cardinality increases
maximum mass by at most J/a. -/
theorem max_mass_increment_bound (a b n j : Nat)
    (ha : 0<a) (hn : 0<n) (hlo : a+n+j-1  ≤  b) (hhi : b  ≤  a+2*(n-1)) :
    sizeMaxMass a b (n+j)   ≤   sizeMaxMass a b n+(j:ℚ)/(a:ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev := ih (by omega)
    let t := a+2*(n+j)-b-1
    have ht : 0<t := by dsimp [t];omega
    have htn : t<n+j := by dsimp [t];omega
    have hr : b+(t+1)=a+2*(n+j) := by dsimp [t];omega
    have hinc := max_mass_card_increment a b (n+j) t (by omega) ht htn hr
    have ha' : (0:ℚ)<a := by exact_mod_cast ha
    have hterm : 1/((a+t:Nat):ℚ)  ≤  1/(a:ℚ) := by
      exact one_div_le_one_div_of_le ha' (by exact_mod_cast (show a  ≤  a+t by omega))
    rw [show n+(j+1)=n+j+1 by omega,hinc]
    rw [Nat.cast_succ,add_div]
    linarith
#print axioms min_mass_increment_bound
#print axioms max_mass_increment_bound
end Erdos287
namespace Erdos287
/-- At sufficiently large endpoints, every gap-feasible length within
J steps, in either direction, still lies strictly in the mass-feasible band.
This excludes arbitrary fixed-width edge strips unconditionally. -/
theorem eventually_nearby_lengths_interior (J : Nat) :
    ∃ B : Nat,∀ a b : Nat,B ≤ b→∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      (∀ j : Nat,j ≤ J → a+(a::ys).length+j-1 ≤ b →
        sizeMinMass a b ((a::ys).length+j)<1) ∧
      (∀ j : Nat,j ≤ J → j<(a::ys).length → b ≤ a+2*((a::ys).length-j-1) →
        1<sizeMaxMass a b ((a::ys).length-j)) := by
  obtain ⟨B,hB⟩ := eventually_mass_margins (8*J)
  refine ⟨B,?_⟩
  intro a b hb ys h hm
  obtain ⟨hmin,hmax⟩ := hB a b hb ys h hm
  obtain ⟨hab,_⟩ := counterexample_endpoint_bounds a b ys h hm
  have ha : 0<a := by have := h.2.1 a (by simp);omega
  have hg := h.2.2.1
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hs := gap_index_distance (a::ys) hg 0 ys.length (by omega) (by simp)
  rw [hlast] at hs
  simp only [List.getElem_cons_zero] at hs
  have hbpos : 0<b := by omega
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  have hb' : (0:ℚ)<b := by exact_mod_cast hbpos
  have hmargin (j : Nat) (hj : j ≤ J) : (j:ℚ)/(a:ℚ) ≤ ((8*J:Nat):ℚ)/b := by
    apply (div_le_div_iff₀ ha' hb').mpr
    push_cast
    have hjq : (j:ℚ) ≤ J := by exact_mod_cast hj
    have habq : (b:ℚ) ≤ 8*(a:ℚ) := by exact_mod_cast hab.le
    nlinarith [mul_le_mul_of_nonneg_left habq (show (0:ℚ) ≤ j by positivity),
      mul_le_mul_of_nonneg_right hjq ha'.le]
  constructor
  · intro j hj hjlo
    have hh := min_mass_increment_bound a b (a::ys).length j ha (by simp) hjlo (by simp;omega)
    linarith [hmargin j hj]
  · intro j hj hjlen hjhi
    have hh := max_mass_increment_bound a b ((a::ys).length-j) j ha (by omega) (by have hl : (a::ys).length=ys.length+1 := rfl; omega) hjhi
    rw [show (a::ys).length-j+j=(a::ys).length by omega] at hh
    linarith [hmargin j hj]
#print axioms eventually_nearby_lengths_interior
end Erdos287
