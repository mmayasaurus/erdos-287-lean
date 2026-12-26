import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Erdos287

/-- Idealized Peng second-moment inequality already imposes a lower
    limit on the distribution level before positive error terms. -/
theorem occupancy_level_necessary (G d T b:ℝ)
    (hG:0<G) (hd:0<d) (hT:0<T) (hb:0<b)
    (hcert:G/T+2/b<G/d) :
    2*d<G*b := by
  have hpos : 0<G/T := div_pos hG hT
  have hh : 2/b<G/d := by linarith
  exact (div_lt_div_iff₀ hb hd).mp hh

theorem occupancy_threshold (G d T b:ℝ)
    (hG:0<G) (hd:0<d) (hT:0<T) (hb:0<b)
    (hcert:G/T+2/b<G/d) :
    0<G-2*d/b ∧ G*d/(G-2*d/b)<T := by
  have hb' := occupancy_level_necessary G d T b hG hd hT hb hcert
  have hd' : 2*d/b<G := (div_lt_iff₀ hb).2 (by linarith)
  have hpos : 0<G-2*d/b := by linarith
  refine ⟨hpos,(div_lt_iff₀ hpos).2 ?_⟩
  have h1 := mul_lt_mul_of_pos_right hcert hd
  rw [div_mul_cancel₀ G hd.ne'] at h1
  have h2 : G*d/T<G-2*d/b := by
    have he : (G/T+2/b)*d=G*d/T+2*d/b := by ring
    rw [he] at h1
    linarith
  have h3 := (div_lt_iff₀ hT).mp h2
  simpa [mul_comm] using h3

/-- When the allowed geometric group ratio is strictly below four,
    even the optimistic second-moment certificate fails at the
    classical level b≤1/2, regardless of the occupancy T. -/
theorem classical_level_occupancy_barrier (G d T b:ℝ)
    (hG:0<G) (hd:0<d) (hT:0<T) (hb:0<b)
    (hgeom:G<4*d) (hBV:b≤1/2) :
    ¬G/T+2/b<G/d := by
  intro hcert
  have h := occupancy_level_necessary G d T b hG hd hT hb hcert
  have h1 := mul_le_mul_of_nonneg_left hBV hG.le
  nlinarith

/-- A large enough geometric span permits the idealized certificate
    for some positive occupancy, but says nothing about analytic
    error terms or available sieve polynomials. -/
theorem occupancy_possible_iff (G d b:ℝ)
    (hG:0<G) (hd:0<d) (hb:0<b) :
    (∃ T:ℝ,0<T ∧ G/T+2/b<G/d) ↔ 2*d<G*b := by
  constructor
  · rintro ⟨T,hT,hh⟩
    exact occupancy_level_necessary G d T b hG hd hT hb hh
  · intro h
    have hp:0<G/d-2/b := sub_pos.mpr ((div_lt_div_iff₀ hb hd).2 h)
    let T := 2*G/(G/d-2/b)
    have hT : 0<T := by dsimp [T]; positivity
    refine ⟨T,hT,?_⟩
    have hh : G/T=(G/d-2/b)/2 := by
      dsimp [T]
      field_simp
      <;> ring
    rw [hh]
    linarith

#print axioms occupancy_level_necessary
#print axioms occupancy_threshold
#print axioms classical_level_occupancy_barrier
#print axioms occupancy_possible_iff
end Erdos287
