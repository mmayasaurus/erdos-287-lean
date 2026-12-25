module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- A menu lists the allowed integer numerators at one grid. -/
def gridCarry (b : ℕ) (xs ys : List ℕ) : List ℕ :=
  xs.flatMap (fun x => ((ys.filter (fun y=>y%b=0)).map (fun y=>x+y/b)))

theorem mem_gridCarry (b : ℕ) (xs ys : List ℕ) (z : ℕ) (hb : 0<b) :
    z∈gridCarry b xs ys ↔ ∃ x∈xs,∃ y∈ys, b*z=b*x+y := by
  unfold gridCarry
  constructor
  · intro h
    obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,hz⟩ := List.mem_map.mp hy
    have hy' := List.mem_filter.mp hy
    have hdiv : b∣y := Nat.dvd_of_mod_eq_zero (by simpa using hy'.2)
    have hc := Nat.mul_div_cancel' hdiv
    refine ⟨x,hx,y,hy'.1,?_⟩
    rw [←hz,Nat.mul_add,hc]
  · rintro ⟨x,hx,y,hy,he⟩
    have hdiv : b∣y := by
      have h1 : b∣b*z := dvd_mul_right b z
      have h2 : b∣b*x := dvd_mul_right b x
      rw [he] at h1
      exact (Nat.dvd_add_iff_right h2).mpr h1
    have hc := Nat.mul_div_cancel' hdiv
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,List.mem_map.mpr ⟨y,?_,?_⟩⟩
    · exact List.mem_filter.mpr ⟨hy,by simp [Nat.mod_eq_zero_of_dvd hdiv]⟩
    · apply Nat.eq_of_mul_eq_mul_left hb
      rw [Nat.mul_add,hc]
      exact he.symm

/-- A chain of successive refinement factors, coarse to fine.
The output is the exact set of totals that lie on the coarsest grid. -/
def nestedGrid : List ℕ → List (ℕ×List ℕ) → List ℕ
  | xs,[] => xs
  | xs,(b,ys)::tail => gridCarry b xs (nestedGrid ys tail)

def gridScale : List (ℕ×List ℕ) → ℕ
  | []=>1
  | (b,_)::tail=>b*gridScale tail

def rawGridMass : List ℕ → List (ℕ×List ℕ) → ℕ → Prop
  | xs,[],z=>z∈xs
  | xs,(b,ys)::tail,z=>
      ∃ x∈xs,∃ y,rawGridMass ys tail y ∧ z=x*(b*gridScale tail)+y

theorem gridScale_pos (L : List (ℕ×List ℕ))
    (h : ∀ t∈L,0<t.1) : 0<gridScale L := by
  induction L with
  | nil=>simp [gridScale]
  | cons t L ih=>
    rcases t with ⟨b,ys⟩
    simp only [gridScale]
    exact Nat.mul_pos (h (b,ys) (by simp)) (ih (fun t ht=>h t (by simp [ht])))

/-- Exact equivalence of recursive carries and the single fully cleared sum.
The full product of refinement factors never needs to be computed by checker. -/
theorem nestedGrid_exact (xs : List ℕ) (L : List (ℕ×List ℕ)) (z : ℕ)
    (h : ∀ t∈L,0<t.1) :
    z∈nestedGrid xs L ↔ rawGridMass xs L (gridScale L*z) := by
  induction L generalizing xs z with
  | nil=>simp [nestedGrid,rawGridMass,gridScale]
  | cons t L ih=>
    rcases t with ⟨b,ys⟩
    have hb : 0<b := h (b,ys) (by simp)
    have ht : ∀ t∈L,0<t.1 := fun t hm=>h t (by simp [hm])
    have hp := gridScale_pos L ht
    simp only [nestedGrid,rawGridMass,gridScale]
    rw [mem_gridCarry _ _ _ _ hb]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      refine ⟨x,hx,gridScale L*y,(ih ys y ht).mp hy,?_⟩
      calc
        b*gridScale L*z=gridScale L*(b*z):=by ring
        _=gridScale L*(b*x+y):=by rw [he]
        _=x*(b*gridScale L)+gridScale L*y:=by ring
    · rintro ⟨x,hx,y,hy,he⟩
      have hd : gridScale L∣y := by
        have h1 : gridScale L∣b*gridScale L*z := by
          refine ⟨b*z,by ring⟩
        have h2 : gridScale L∣x*(b*gridScale L) := by
          refine ⟨x*b,by ring⟩
        rw [he] at h1
        exact (Nat.dvd_add_iff_right h2).mpr h1
      obtain ⟨k,hk⟩ := hd
      refine ⟨x,hx,k,(ih ys k ht).mpr (by rwa [←hk]),?_⟩
      apply Nat.eq_of_mul_eq_mul_left hp
      calc
        gridScale L*(b*z)=b*gridScale L*z:=by ring
        _=x*(b*gridScale L)+y:=he
        _=gridScale L*(b*x+k):=by rw [hk];ring

/-- Dyadic range contraction: if all level menus have entries at most M,
the carried totals are at most 2M, independent of depth. -/
theorem gridCarry_bound (b M : ℕ) (xs ys : List ℕ)
    (hb : 2≤b) (hx : ∀ x∈xs,x≤M) (hy : ∀ y∈ys,y≤2*M) :
    ∀ z∈gridCarry b xs ys,z≤2*M := by
  intro z hz
  obtain ⟨x,hx',y,hy',he⟩ := (mem_gridCarry b xs ys z (by omega)).mp hz
  have h1 := hx x hx'
  have h2 := hy y hy'
  by_contra! hc
  have hl : b*(M+1)≤b*(z-x) := Nat.mul_le_mul_left b (by omega)
  have hr : 2*(M+1)≤b*(M+1) := Nat.mul_le_mul_right _ hb
  have hd : b*(z-x)=y := by rw [Nat.mul_sub,he];omega
  omega

theorem nestedGrid_bound (xs : List ℕ) (L : List (ℕ×List ℕ)) (M : ℕ)
    (hx : ∀ x∈xs,x≤M)
    (h : ∀ t∈L,2≤t.1∧∀ y∈t.2,y≤M) :
    ∀ z∈nestedGrid xs L,z≤2*M := by
  induction L generalizing xs with
  | nil=>intro z hz;have := hx z hz;omega
  | cons t L ih=>
    rcases t with ⟨b,ys⟩
    have ht := h (b,ys) (by simp)
    exact gridCarry_bound b M xs (nestedGrid ys L) ht.1 hx
      (ih ys ht.2 (fun t hm=>h t (by simp [hm])))

#print axioms mem_gridCarry
#print axioms nestedGrid_exact
#print axioms nestedGrid_bound
end Erdos287

namespace Erdos287
/-- Fixed-point example: local menus {0,1,2,3} on successively halved grids.
After a few levels, there are only six distinct possible integer totals. -/
def nestedGridSet (xs : List ℕ) (L : List (ℕ×List ℕ)) : List ℕ :=
  (nestedGrid xs L).eraseDups

theorem gridCarry_small_demo :
    (gridCarry 2 [0,1,2,3] [0,1,2,3,4,5]).eraseDups.Perm [0,1,2,3,4,5] := by decide +kernel

theorem nestedGrid_two_level_conflict :
    1∉nestedGrid [0] [(2,[0,1]),(3,[0,1,2])] := by decide +kernel

#print axioms gridCarry_small_demo
#print axioms nestedGrid_two_level_conflict
end Erdos287

namespace Erdos287
/-- Set-valued implementation deduplicates intermediate states rather
than allowing repeated witnesses to multiply the list length. -/
def gridCarrySet (b : ℕ) (xs ys : List ℕ) : List ℕ :=
  (gridCarry b xs ys).eraseDups

def nestedGridFast : List ℕ→List (ℕ×List ℕ)→List ℕ
  | xs,[]=>xs.eraseDups
  | xs,(b,ys)::tail=>gridCarrySet b xs (nestedGridFast ys tail)

theorem nestedGridFast_mem (xs : List ℕ) (L : List (ℕ×List ℕ)) (z : ℕ) :
    z∈nestedGridFast xs L ↔ z∈nestedGrid xs L := by
  induction L generalizing xs z with
  | nil=>simp [nestedGridFast,nestedGrid]
  | cons t L ih=>
    rcases t with ⟨b,ys⟩
    simp only [nestedGridFast,nestedGrid,gridCarrySet,List.mem_eraseDups]
    unfold gridCarry
    simp only [List.mem_flatMap,List.mem_map,List.mem_filter,ih]

theorem nestedGridFast_exact (xs : List ℕ) (L : List (ℕ×List ℕ)) (z : ℕ)
    (h : ∀ t∈L,0<t.1) :
    z∈nestedGridFast xs L ↔ rawGridMass xs L (gridScale L*z) :=
  (nestedGridFast_mem xs L z).trans (nestedGrid_exact xs L z h)

theorem nestedGridFast_bound (xs : List ℕ) (L : List (ℕ×List ℕ)) (M : ℕ)
    (hx : ∀ x∈xs,x≤M)
    (h : ∀ t∈L,2≤t.1∧∀ y∈t.2,y≤M) :
    ∀ z∈nestedGridFast xs L,z≤2*M :=
  fun z hz=>nestedGrid_bound xs L M hx h z ((nestedGridFast_mem xs L z).mp hz)

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem nestedGridFast_thousand :
    (nestedGridFast [0,1,2,3] (List.replicate 1000 (2,[0,1,2,3]))).Perm [0,1,2,3,4,5] := by
  decide +kernel

#print axioms nestedGridFast_exact
#print axioms nestedGridFast_bound
#print axioms nestedGridFast_thousand
end Erdos287
