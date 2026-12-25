import AnchorPrimeForbidden
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- If adjustments are restricted to smooth denominators, large prime
or twice-prime carrier sites in the old list cannot be repaired. -/
theorem smooth_correction_forbidden (old xs : List ℕ) (M Y : ℕ)
    (h : Counterexample xs) (hmax : ∀ d∈xs,d≤M)
    (hchange : ∀ d∈old, d∉xs → ∀ p : ℕ,p.Prime→p∣d→p≤Y)
    (p : ℕ) (hp : p.Prime) (hp3 : 3<p) (hY : Y<p) (hb : M<3*p) :
    p∉old ∧ 2*p∉old := by
  obtain ⟨h1,h2⟩ := prime_or_double_forbidden xs M p h hmax hp hb hp3
  constructor
  · intro hm
    exact (not_le_of_gt hY) (hchange p hm h1 p hp (dvd_refl _))
  · intro hm
    exact (not_le_of_gt hY) (hchange (2*p) hm h2 p hp (dvd_mul_left _ _))

/-- If all changes are smooth, every forbidden carrier in an interval
must already be absent. No assumption on how many corrections are made. -/
theorem smooth_reservoir_precondition (old xs : List ℕ) (M Y : ℕ)
    (h : Counterexample xs) (hmax : ∀ d∈xs,d≤M)
    (hchange : ∀ d∈old, d∉xs → ∀ p : ℕ,p.Prime→p∣d→p≤Y)
    (S : Finset ℕ)
    (hS : ∀ d∈S,∃ p : ℕ,p.Prime ∧ 3<p ∧ Y<p ∧ M<3*p ∧ (d=p∨d=2*p)) :
    Disjoint S old.toFinset := by
  classical
  apply Finset.disjoint_left.mpr
  intro d hd hm
  obtain ⟨p,hp,hp3,hY,hb,he⟩ := hS d hd
  have hh := smooth_correction_forbidden old xs M Y h hmax hchange p hp hp3 hY hb
  rw [List.mem_toFinset] at hm
  rcases he with rfl|rfl
  · exact hh.1 hm
  · exact hh.2 hm

#print axioms smooth_correction_forbidden
#print axioms smooth_reservoir_precondition
end Erdos287
