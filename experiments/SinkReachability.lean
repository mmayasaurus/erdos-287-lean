import MixedBlockImplications
open scoped BigOperators
namespace Erdos287

/-- Restrict directed edges to vertices inside the remaining set. -/
def remainingEdge {I : Type*} (V : Finset I) (edge : I→I→Prop) (u v : I) :=
  u∈V ∧ v∈V ∧ edge u v

noncomputable def reachableWithin {I : Type*} [DecidableEq I]
    (V:Finset I) (edge:I→I→Prop) (u:I) : Finset I :=
  by classical exact V.filter (fun v=>Relation.ReflTransGen (remainingEdge V edge) u v)

theorem reachableWithin_self {I:Type*} [DecidableEq I]
    (V:Finset I) (edge:I→I→Prop) (u:I) (hu:u∈V) :
    u∈reachableWithin V edge u := by
  classical
  exact Finset.mem_filter.mpr ⟨hu,Relation.ReflTransGen.refl⟩

theorem reachableWithin_subset {I:Type*} [DecidableEq I]
    (V:Finset I) (edge:I→I→Prop) (u v:I)
    (hv:v∈reachableWithin V edge u) :
    reachableWithin V edge v⊆reachableWithin V edge u := by
  classical
  intro r hr
  obtain ⟨hrV,hvr⟩ := Finset.mem_filter.mp hr
  have huv := (Finset.mem_filter.mp hv).2
  exact Finset.mem_filter.mpr ⟨hrV,huv.trans hvr⟩

/-- A minimum-cardinality reachability set is a sink strongly
    connected component of a finite directed graph. -/
theorem minimum_reachability_sink {I:Type*} [DecidableEq I]
    (V:Finset I) (edge:I→I→Prop) (hV:V.Nonempty) :
    ∃ C⊆V,C.Nonempty ∧
      (∀ u∈C,∀ v∈V,edge u v→v∈C) ∧
      (∀ u∈C,∀ v∈C,Relation.ReflTransGen (remainingEdge V edge) u v) := by
  classical
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image V
    (fun v=>(reachableWithin V edge v).card) hV
  let C := reachableWithin V edge u
  have hCV:C⊆V := Finset.filter_subset _ _
  have hC:C.Nonempty := ⟨u,reachableWithin_self V edge u hu⟩
  have heq : ∀ v∈C,reachableWithin V edge v=C := by
    intro v hv
    have hsub := reachableWithin_subset V edge u v hv
    have hcard := hmin v (hCV hv)
    exact Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨C,hCV,hC,?_,?_⟩
  · intro v hv r hr her
    have hvR := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨hr,hvR.tail ⟨hCV hv,hr,her⟩⟩
  · intro v hv r hr
    have hh : r∈reachableWithin V edge v := by rwa [heq v hv]
    exact (Finset.mem_filter.mp hh).2

#print axioms minimum_reachability_sink
end Erdos287
