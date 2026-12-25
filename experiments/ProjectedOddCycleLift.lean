import ProjectedExactOne
import ExactOneRowGeometry
open scoped BigOperators
/-- No global assignment can meet all odd-cycle rows when each projected
row is exclusive-one. Conditional private menus are allowed. -/
theorem projected_odd_cycle_impossible {n : ℕ} {G : Type*} [AddCommGroup G]
    (a b t : Fin n→G) (R : Fin n→Bool→Bool→Set G)
    (f : Equiv.Perm (Fin n)) (k : ℕ) (hn : n=2*k+1)
    (h10 : ∀ i,t i-a i∈R i true false)
    (h01 : ∀ i,t i-b i∈R i false true)
    (h00 : ∀ i,t i∉R i false false)
    (h11 : ∀ i,t i-a i-b i∉R i true true)
    (x : Fin n→Bool)
    (h : ∀ i,admitted (a i) (b i) (t i) (R i) (x i) (x (f i))) : False := by
  let y : Fin n→ℕ := fun i=>if x i then 1 else 0
  apply odd_cycle_exact_one y f k hn
  intro i
  have he := (projected_exact_one_iff (a i) (b i) (t i) (R i)).mpr ⟨h10 i,h01 i,h00 i,h11 i⟩
  have hx := (he _ _).mp (h i)
  unfold y
  cases h1:x i <;> cases h2:x (f i) <;> simp_all
#print axioms projected_odd_cycle_impossible
