module
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
/-- If a finite monotone path crosses a target, its final below-target
and first above-target states can be chosen with a gap no greater than
the maximum single transition. -/
theorem crossing_bracket (f : ℕ → ℚ) (N : ℕ) (t eps : ℚ)
    (h0 : f 0≤t) (hN : t<f N)
    (hstep : ∀ i<N, f (i+1)≤f i+eps) :
    ∃ i<N, f i≤t ∧ t<f (i+1) ∧ t-eps<f i ∧ f (i+1)≤t+eps := by
  have h : ∃ i<N, f i≤t ∧ t<f (i+1) := by
    induction N with
    | zero => linarith
    | succ N ih =>
      by_cases hp : t<f N
      · obtain ⟨i,hi,hlo,hhi⟩ := ih hp (fun i hi => hstep i (by omega))
        exact ⟨i,by omega,hlo,hhi⟩
      · exact ⟨N,by omega,by linarith,hN⟩
  obtain ⟨i,hi,hlo,hhi⟩ := h
  have hs := hstep i hi
  exact ⟨i,hi,hlo,hhi,by linarith,by linarith⟩

#print axioms crossing_bracket
end Erdos287
