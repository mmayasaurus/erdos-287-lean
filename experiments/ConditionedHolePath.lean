import Mathlib.Tactic
open scoped BigOperators
namespace ConditionedHoles

def feasible (v : ℕ→ℕ) (N h : ℕ) (x : Fin h → ℕ) : Prop :=
  (∀ i,x i < N) ∧ ∀ i j,i < j → v (x i)+2≤v (x j)

/-- Coordinatewise minimum of two feasible ordered packs is feasible. -/
theorem min_feasible (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y) :
    feasible v N h (fun i=>min (x i) (y i)) := by
  constructor
  · intro i; exact (min_le_left _ _).trans_lt (hx.1 i)
  · intro i j hij
    change v (min (x i) (y i))+2≤v (min (x j) (y j))
    rcases le_total (x j) (y j) with hh|hh
    · rw [min_eq_left hh]
      exact (Nat.add_le_add_right (hv.monotone (min_le_left _ _)) 2).trans (hx.2 i j hij)
    · rw [min_eq_right hh]
      exact (Nat.add_le_add_right (hv.monotone (min_le_right _ _)) 2).trans (hy.2 i j hij)

theorem feasible_mono (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v)
    (x : Fin h→ℕ) (hx : feasible v N h x) : StrictMono x := by
  intro i j hij
  have hh := hx.2 i j hij
  by_contra hn
  have := hv.monotone (le_of_not_gt hn)
  omega

/-- A coordinate can move one allowed-site step left toward a
coordinatewise smaller feasible pack, once earlier coordinates agree. -/
theorem left_slide (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (i : Fin h) (hi : y i < x i) (hpre : ∀ j < i,x j=y j) :
    feasible v N h (Function.update x i (x i-1)) := by
  classical
  constructor
  · intro j
    by_cases he:j=i
    · subst j; simp; have := hx.1 i;omega
    · simpa [Function.update_of_ne he] using hx.1 j
  · intro j k hjk
    by_cases hj:j=i
    · subst j
      have hne : k≠i := ne_of_gt hjk
      simp only [Function.update_self,Function.update_of_ne hne]
      exact (Nat.add_le_add_right (hv.monotone (by omega : x i-1≤x i)) 2).trans (hx.2 _ _ hjk)
    · by_cases hk:k=i
      · subst k
        simp only [Function.update_self,Function.update_of_ne hj]
        rw [hpre j hjk]
        exact (hy.2 j i hjk).trans (hv.monotone (by omega : y i≤x i-1))
      · simp only [Function.update_of_ne hj,Function.update_of_ne hk]
        exact hx.2 j k hjk

def indexSum {h : ℕ} (x : Fin h→ℕ) : ℕ := ∑ i,x i
def slide {h : ℕ} (x y : Fin h→ℕ) : Prop :=
  ∃ i,x i≠0 ∧ y=Function.update x i (x i-1)

/-- The directed left-slide relation reaches any coordinatewise
smaller feasible packing. Termination uses the sum of indices. -/
theorem left_reachable (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (hle : ∀ i,y i≤x i) :
    Relation.ReflTransGen (fun x y => feasible v N h x ∧ feasible v N h y ∧ slide x y) x y := by
  classical
  by_cases he:x=y
  · subst y; exact Relation.ReflTransGen.refl
  let A := (Finset.univ : Finset (Fin h)).filter (fun i=>y i < x i)
  have hA : A.Nonempty := by
    by_contra hn
    apply he
    funext i
    have hno : i∉A := fun hi=>hn ⟨i,hi⟩
    simp [A] at hno
    exact le_antisymm hno (hle i)
  let i := A.min' hA
  have hi : y i < x i := (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
  have hpre : ∀ j < i,x j=y j := by
    intro j hj
    by_contra hn
    have hh : y j < x j := lt_of_le_of_ne (hle j) (Ne.symm hn)
    have hmem : j∈A := by simp [A,hh]
    exact (not_le_of_gt hj) (Finset.min'_le A j hmem)
  let z := Function.update x i (x i-1)
  have hz := left_slide v N h hv x y hx hy i hi hpre
  have hzy : ∀ j,y j≤z j := by
    intro j
    by_cases he:j=i
    · subst j; simp [z];omega
    · simpa [z,Function.update_of_ne he] using hle j
  have hsum : indexSum z < indexSum x := by
    have h1 : (∑ j∈(Finset.univ.erase i),z j)=∑ j∈(Finset.univ.erase i),x j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [z,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 := Finset.sum_erase_add (s:=Finset.univ) z (Finset.mem_univ i)
    have h3 := Finset.sum_erase_add (s:=Finset.univ) x (Finset.mem_univ i)
    have h4 : z i=x i-1 := by simp [z]
    unfold indexSum
    omega
  have hstep : feasible v N h x ∧ feasible v N h z ∧ slide x z := ⟨hx,hz,i,by omega,rfl⟩
  have hr : Relation.ReflTransGen (fun x y => feasible v N h x ∧ feasible v N h y ∧ slide x y) x z := Relation.ReflTransGen.single hstep
  exact hr.trans (left_reachable v N h hv z y hz hy hzy)
termination_by indexSum x
#print axioms min_feasible
#print axioms left_slide
#print axioms left_reachable

end ConditionedHoles
