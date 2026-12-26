import ConditionedHoleMass
open scoped BigOperators
namespace ConditionedHoles
def adjacentSlide {h : ℕ} (v : ℕ→ℕ) (N : ℕ) (x y : Fin h→ℕ) : Prop :=
  feasible v N h x ∧ feasible v N h y ∧ (slide x y ∨ slide y x)

theorem all_connected (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y) :
    Relation.ReflTransGen (adjacentSlide v N) x y := by
  let z := fun i=>min (x i) (y i)
  have hz := min_feasible v N h hv x y hx hy
  have h1 := left_reachable v N h hv x z hx hz (fun i=>min_le_left _ _)
  have h2 := left_reachable v N h hv y z hy hz (fun i=>min_le_right _ _)
  have hm : ∀ a b : Fin h→ℕ, feasible v N h a ∧ feasible v N h b ∧ slide a b → adjacentSlide v N a b :=
    fun a b h=>⟨h.1,h.2.1,Or.inl h.2.2⟩
  have hsym : Symmetric (adjacentSlide (h:=h) v N) := fun a b h=>⟨h.2.1,h.1,h.2.2.symm⟩
  have hh1 := Relation.ReflTransGen.mono hm x z h1
  have hh2 := Relation.ReflTransGen.mono hm y z h2
  have hrev : ∀ a b : Fin h→ℕ, Relation.ReflTransGen (adjacentSlide v N) a b → Relation.ReflTransGen (adjacentSlide v N) b a := by
    intro a b hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u t hr hs ih => exact (Relation.ReflTransGen.single (hsym hs)).trans ih
  exact hh1.trans (hrev y z hh2)
#print axioms all_connected

/-- All feasible masks of fixed size form a bounded-step mass ladder.
If their envelope straddles T, there is a mask just below T. -/
theorem connected_mass_bracket (v : ℕ→ℕ) (N h A G : ℕ) (C T : ℚ)
    (hv : StrictMono v) (hA : 0 < A)
    (hmin : ∀ i < N,A≤v i)
    (hstep : ∀ i,i+1 < N → v (i+1)≤v i+G)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (hlo : mass v C y≤T) (hhi : T≤mass v C x) :
    ∃ z,feasible v N h z ∧ 0≤T-mass v C z ∧ T-mass v C z≤(G:ℚ)/((A:ℚ)*A) := by
  have hr := all_connected v N h hv x y hx hy
  induction hr with
  | refl =>
    have hh : 0≤(G:ℚ)/((A:ℚ)*A) := by positivity
    exact ⟨x,hx,by linarith,by linarith⟩
  | @tail u z hr hstep' ih =>
    obtain ⟨hu,hz,hs⟩ := hstep'
    by_cases hc : mass v C u≤T
    · exact ih hu hc
    · have hh : |mass v C u-mass v C z|≤(G:ℚ)/((A:ℚ)*A) := by
        rcases hs with hs|hs
        · exact slide_mass_bound v N h A G C hv hA hmin hstep u z hu hs
        · rw [abs_sub_comm]
          exact slide_mass_bound v N h A G C hv hA hmin hstep z u hz hs
      refine ⟨z,hz,by linarith,?_⟩
      have hl := le_abs_self (mass v C u-mass v C z)
      linarith
#print axioms connected_mass_bracket
end ConditionedHoles
