import ResidueRunLabels
open scoped BigOperators
namespace ConditionedHoles
/-- Interpolation does survive inside a single exact-residue
single-slide component, with the same quantitative step size. -/
theorem residue_component_bracket {G : Type*} [AddCommGroup G] [DecidableEq G]
    (v : ℕ→ℕ) (N h A B : ℕ) (C T : ℚ) (w : ℕ→G)
    (hv : StrictMono v) (hA : 0 < A)
    (hmin : ∀ i < N,A≤v i) (hstep : ∀ i,i+1 < N → v (i+1)≤v i+B)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (hl : ∀ i,runLabel w (x i)=runLabel w (y i))
    (hlo : mass v C y≤T) (hhi : T≤mass v C x) :
    ∃ z,feasible v N h z ∧ rowWeight w z=rowWeight w x ∧
      0≤T-mass v C z ∧ T-mass v C z≤(B:ℚ)/((A:ℚ)*A) := by
  have hr := (canonical_residue_components v N h hv w x y hx hy).mpr hl
  have he : ∀ u z : Fin h→ℕ, Relation.ReflTransGen (residueSlide v N w) u z → rowWeight w u=rowWeight w z := by
    intro u z hh
    induction hh with
    | refl => rfl
    | tail _ hs ih => exact ih.trans hs.2
  clear hl
  induction hr with
  | refl =>
    have hh : 0≤(B:ℚ)/((A:ℚ)*A) := by positivity
    exact ⟨x,hx,rfl,by linarith,by linarith⟩
  | @tail u z hr hs ih =>
    obtain ⟨⟨hu,hz,hs⟩,hw⟩ := hs
    by_cases hc : mass v C u≤T
    · exact ih hu hc
    · have hh : |mass v C u-mass v C z|≤(B:ℚ)/((A:ℚ)*A) := by
        rcases hs with hs|hs
        · exact slide_mass_bound v N h A B C hv hA hmin hstep u z hu hs
        · rw [abs_sub_comm]
          exact slide_mass_bound v N h A B C hv hA hmin hstep z u hz hs
      refine ⟨z,hz,hw.symm.trans (he x u hr).symm,by linarith,?_⟩
      have hh' := le_abs_self (mass v C u-mass v C z)
      linarith
#print axioms residue_component_bracket
end ConditionedHoles
