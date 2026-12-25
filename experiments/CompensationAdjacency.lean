import Mathlib.Tactic
open scoped BigOperators
/-! Among L Boolean sites, at least 2k-L-1 adjacent pairs
are both selected if k sites are selected. -/
def ones : List Bool→ℕ
  | [] => 0
  | x::xs => (if x then 1 else 0)+ones xs
def adjacentOnes : List Bool→ℕ
  | [] => 0
  | [_] => 0
  | x::y::xs => (if x&&y then 1 else 0)+adjacentOnes (y::xs)
theorem adjacent_occupancy_aux (x : Bool) (xs : List Bool) :
    2*ones (x::xs) ≤ (x::xs).length+adjacentOnes (x::xs)+(if x then 1 else 0) := by
  induction xs generalizing x with
  | nil => cases x <;> decide
  | cons y ys ih =>
    have h := ih y
    cases x <;> cases y <;> simp [ones,adjacentOnes] at h ⊢ <;> omega
theorem adjacent_occupancy (L : List Bool) :
    2*ones L≤L.length+adjacentOnes L+1 := by
  cases L with
  | nil => decide
  | cons x xs =>
    have h := adjacent_occupancy_aux x xs
    cases x <;> simp only [List.length_cons] at h ⊢ <;> simp at h <;> omega
/-- A chain of selected denominators with gaps 1 or 2 cannot span
an odd distance unless some gap is exactly 1. -/
theorem odd_span_requires_unit_gap (L : List ℕ)
    (h : ∀ d∈L,d=1 ∨ d=2) (ho : L.sum%2=1) :
    1∈L := by
  by_contra hn
  have hall : ∀ d∈L,d=2 := fun d hd=>(h d hd).resolve_left (fun he=>hn (he ▸ hd))
  have aux (A : List ℕ) (hA : ∀ d∈A,d=2) : A.sum=2*A.length := by
    induction A with
    | nil => rfl
    | cons d ds ih =>
      have hd := hA d (by simp)
      have hh := ih (fun d hd=>hA d (List.mem_cons_of_mem _ hd))
      simp [hd,hh]
      omega
  have hs := aux L hall
  omega
#print axioms adjacent_occupancy
#print axioms odd_span_requires_unit_gap
theorem weighted_edge_occupancy {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x y : ι→Bool) (w : ι→ℚ)
    (hw : ∀ i∈S,0≤w i) (hg : ∀ i∈S,x i=true ∨ y i=true) :
    (∑ i∈S,w i)+(∑ i∈S,if x i && y i then w i else 0)=
      ∑ i∈S,((if x i then w i else 0)+(if y i then w i else 0)) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hg i hi
  cases hx : x i <;> cases hy : y i <;> simp_all
#print axioms weighted_edge_occupancy
