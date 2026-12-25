module
public import ComponentMassGrid
@[expose] public section
namespace Erdos287

/-- A prefix mass lies on its own denominator grid and the suffix grid if
the target lies on both. Bézout combines them into the intersection grid. -/
theorem boundary_grid (x y : ℚ) (A B G u v : ℤ)
    (hA : IsIntegralQ ((A:ℚ)*x))
    (hB : IsIntegralQ ((B:ℚ)*y))
    (ht : IsIntegralQ ((B:ℚ)*(x+y)))
    (hbez : u*A+v*B=G) :
    IsIntegralQ ((G:ℚ)*x) := by
  have hxB : IsIntegralQ ((B:ℚ)*x) := by
    have hh := integral_sub _ _ ht hB
    convert hh using 1 <;> ring
  have hsum := integral_add _ _ (integral_int_mul u _ hA) (integral_int_mul v _ hxB)
  have he : (u:ℚ)*((A:ℚ)*x)+(v:ℚ)*((B:ℚ)*x)=(G:ℚ)*x := by
    have hq : (u:ℚ)*(A:ℚ)+(v:ℚ)*(B:ℚ)=G := by exact_mod_cast hbez
    calc
      _=((u:ℚ)*(A:ℚ)+(v:ℚ)*(B:ℚ))*x:=by ring
      _=_:=by rw [hq]
  rwa [he] at hsum

/-- Exact transition between two consecutive boundary grids.  A state is a
prefix numerator on its prescribed grid, not on the global LCM. -/
def boundaryStep (A B D : ℕ) (xs ys : List ℕ) : List ℕ :=
  ((xs.flatMap (fun x=>ys.map (fun y=>(B*(D*x+A*y), A*D)))).filter
    (fun z=>z.1%z.2=0)).map (fun z=>z.1/z.2)

theorem boundaryStep_mem (A B D z : ℕ) (xs ys : List ℕ)
    (hA : 0<A) (hD : 0<D) :
    z∈boundaryStep A B D xs ys ↔
      ∃ x∈xs,∃ y∈ys,A*D*z=B*(D*x+A*y) := by
  unfold boundaryStep
  constructor
  · intro hz
    obtain ⟨w,hw,hz'⟩ := List.mem_map.mp hz
    have hw' := List.mem_filter.mp hw
    obtain ⟨x,hx,hv⟩ := List.mem_flatMap.mp hw'.1
    obtain ⟨y,hy,hyw⟩ := List.mem_map.mp hv
    subst w
    have hdiv : A*D∣B*(D*x+A*y) := Nat.dvd_of_mod_eq_zero (by simpa using hw'.2)
    refine ⟨x,hx,y,hy,?_⟩
    rw [←hz']
    exact Nat.mul_div_cancel' hdiv
  · rintro ⟨x,hx,y,hy,he⟩
    have hdiv : A*D∣B*(D*x+A*y) := ⟨z,he.symm⟩
    apply List.mem_map.mpr
    refine ⟨(B*(D*x+A*y),A*D),?_,?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,?_⟩
      simp [Nat.mod_eq_zero_of_dvd hdiv]
    · apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hD)
      rw [Nat.mul_div_cancel' hdiv,he]

#print axioms boundary_grid
#print axioms boundaryStep_mem
end Erdos287

namespace Erdos287
/-- On the boundary grid the arithmetic condition may be transferred to
actual rational addition without searching on the global LCM. -/
theorem boundaryStep_rat (A B D z : ℕ) (xs ys : List ℕ)
    (hA : 0<A) (hB : 0<B) (hD : 0<D) :
    z∈boundaryStep A B D xs ys ↔
      ∃ x∈xs,∃ y∈ys,(z:ℚ)/B=(x:ℚ)/A+(y:ℚ)/D := by
  rw [boundaryStep_mem _ _ _ _ _ _ hA hD]
  have ha : (A:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hA
  have hb : (B:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hB
  have hd : (D:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hD
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨x,hx,y,hy,?_⟩
    have heq : (A:ℚ)*(D:ℚ)*z=(B:ℚ)*((D:ℚ)*x+(A:ℚ)*y) := by exact_mod_cast he
    field_simp
    linarith
  · rintro ⟨x,hx,y,hy,he⟩
    refine ⟨x,hx,y,hy,?_⟩
    field_simp at he
    have heq : (A:ℚ)*(D:ℚ)*z=(B:ℚ)*((D:ℚ)*x+(A:ℚ)*y) := by nlinarith
    exact_mod_cast heq

/-- Incomparable grids 6,10,15: prefix/suffix intersections are only 6
and 15, and the target can be checked without ever scaling all to 30. -/
theorem boundaryStep_incomparable_demo :
    1∈boundaryStep 15 1 15
      (boundaryStep 6 15 10 (boundaryStep 1 6 6 [0] [0,1,2,3,4,5]) [0,1,2,3,4,5])
      [0,1,2,3,4,5] := by decide +kernel
#print axioms boundaryStep_rat
#print axioms boundaryStep_incomparable_demo
end Erdos287

namespace Erdos287
/-- Chained boundary transitions: arbitrary nonnested input grids,
with prescribed intermediate grids and deduplication. -/
def boundaryRun : ℕ→List ℕ→List (ℕ×ℕ×List ℕ)→List ℕ
  | _,xs,[]=>xs.eraseDups
  | A,xs,(B,D,ys)::rest=>boundaryRun B ((boundaryStep A B D xs ys).eraseDups) rest

def boundaryRelation : ℕ→List ℕ→List (ℕ×ℕ×List ℕ)→ℕ→Prop
  | _,xs,[],z=>z∈xs
  | A,xs,(B,D,ys)::rest,z=>
      ∃ w : ℕ,(∃ x∈xs,∃ y∈ys,A*D*w=B*(D*x+A*y)) ∧
        boundaryRelation B [w] rest z

/-- The list of possible states is exactly the union of transitions
from its individual states. -/
theorem boundaryRun_union (A : ℕ) (xs : List ℕ) (L : List (ℕ×ℕ×List ℕ)) (z : ℕ) :
    z∈boundaryRun A xs L ↔ ∃ x∈xs,z∈boundaryRun A [x] L := by
  induction L generalizing A xs z with
  | nil=>simp [boundaryRun]
  | cons t L ih=>
    rcases t with ⟨B,D,ys⟩
    simp only [boundaryRun]
    rw [ih]
    constructor
    · rintro ⟨w,hw,hz⟩
      simp only [List.mem_eraseDups] at hw
      unfold boundaryStep at hw
      simp only [List.mem_map,List.mem_filter,List.mem_flatMap] at hw
      obtain ⟨v,⟨⟨x,hx,hv⟩,hmod⟩,hdiv⟩ := hw
      refine ⟨x,hx,?_⟩
      apply (ih B _ z).mpr
      refine ⟨w,?_,hz⟩
      simp only [List.mem_eraseDups,boundaryStep,List.mem_map,List.mem_filter,List.mem_flatMap]
      exact ⟨v,⟨⟨x,by simp,hv⟩,hmod⟩,hdiv⟩
    · rintro ⟨x,hx,hz⟩
      obtain ⟨w,hw,hz⟩ := (ih B _ z).mp hz
      refine ⟨w,?_,hz⟩
      simp only [List.mem_eraseDups,boundaryStep,List.mem_map,List.mem_filter,List.mem_flatMap] at hw ⊢
      obtain ⟨v,⟨⟨u,hu,hv⟩,hmod⟩,hdiv⟩ := hw
      have he : u=x := by simpa using hu
      subst u
      exact ⟨v,⟨⟨x,hx,hv⟩,hmod⟩,hdiv⟩

theorem boundaryRun_exact (A : ℕ) (xs : List ℕ) (L : List (ℕ×ℕ×List ℕ)) (z : ℕ)
    (hA : 0<A) (h : ∀ t∈L,0<t.1∧0<t.2.1) :
    z∈boundaryRun A xs L ↔ boundaryRelation A xs L z := by
  induction L generalizing A xs z with
  | nil=>simp [boundaryRun,boundaryRelation]
  | cons t L ih=>
    rcases t with ⟨B,D,ys⟩
    have ht := h (B,D,ys) (by simp)
    have hr : ∀ t∈L,0<t.1∧0<t.2.1 := fun t hm=>h t (by simp [hm])
    simp only [boundaryRun,boundaryRelation]
    rw [boundaryRun_union]
    constructor
    · rintro ⟨w,hw,hz⟩
      refine ⟨w,?_,(ih B [w] z ht.1 hr).mp hz⟩
      rw [List.mem_eraseDups] at hw
      exact (boundaryStep_mem A B D w xs ys hA ht.2).mp hw
    · rintro ⟨w,hw,hz⟩
      refine ⟨w,?_,(ih B [w] z ht.1 hr).mpr hz⟩
      rw [List.mem_eraseDups]
      exact (boundaryStep_mem A B D w xs ys hA ht.2).mpr hw
#print axioms boundaryRun_union
#print axioms boundaryRun_exact
end Erdos287

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem boundaryRun_demo_full :
    (boundaryRun 1 [0]
      [(6,6,[0,1,2,3,4,5]),(30,10,[0,1,2,3,4,5]),
       (30,15,[0,1,2,3,4,5]),(105,14,[0,1,2,3,4,5]),
       (105,21,[0,1,2,3,4,5]),(385,33,[0,1,2,3,4,5]),
       (77,55,[0,1,2,3,4,5]),(11,77,[0,1,2,3,4,5]),
       (1,143,[0,1,2,3,4,5])]).Perm [0,1,2] := by decide +kernel
#print axioms boundaryRun_demo_full
end Erdos287
