module
public import OffsetParity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- When the target is half of the total available weight, complement
pairs every matching subset with a distinct matching subset. -/
theorem centered_count_even {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    (U : Finset α) (hU : U.Nonempty) (w : α→G) (t : G)
    (h : ∑ x∈U,w x = t+t) :
    2 ∣ (U.powerset.filter (fun S=> ∑ x∈S,w x=t)).card := by
  classical
  let A := U.powerset.filter (fun S=> ∑ x∈S,w x=t)
  apply fixedfree_involution_even A (fun S=>U\S)
  · intro S hS
    obtain ⟨hsub,hsum⟩ := mem_filter.mp hS
    have hsub' := mem_powerset.mp hsub
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr sdiff_subset,?_⟩
    have hsum' := sum_sdiff hsub' (f:=w)
    rw [h,hsum] at hsum'
    exact add_right_cancel hsum'
  · intro S hS
    have hs := mem_powerset.mp (mem_filter.mp hS).1
    ext x
    simp only [mem_sdiff]
    constructor
    · intro h'
      by_contra hn
      exact h'.2 ⟨h'.1,hn⟩
    · intro hx
      exact ⟨hs hx,fun hh=>hh.2 hx⟩
  · intro S hS he
    obtain ⟨x,hx⟩:=hU
    by_cases hm : x∈S
    · have hm' : x∈U\S := by rw [he]; exact hm
      exact (mem_sdiff.mp hm').2 hm
    · have hm' : x∈U\S := mem_sdiff.mpr ⟨hx,hm⟩
      exact hm (he ▸ hm')
#print axioms centered_count_even
end Erdos287
namespace Erdos287
open Finset
/-- In the centered case, pinning any one site gives exactly half the
representations. Thus a parity check on a pinned count recovers the
next bit of the original count. -/
theorem centered_count_half {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    (U : Finset α) (u : α) (hu : u∈U) (w : α→G) (t : G)
    (h : ∑ x∈U,w x=t+t) :
    (U.powerset.filter (fun S=>∑ x∈S,w x=t)).card =
    2*(U.powerset.filter (fun S=>(∑ x∈S,w x=t) ∧ u∈S)).card := by
  classical
  let A := U.powerset.filter (fun S=>∑ x∈S,w x=t)
  let B := A.filter (u∈·)
  let C := A.filter (u∉·)
  have hc : B.card+C.card=A.card := by
    exact card_filter_add_card_filter_not _
  have hcomp : ∀ S∈A,U\S∈A := by
    intro S hS
    obtain ⟨hsub,hsum⟩:=mem_filter.mp hS
    have hsub' := mem_powerset.mp hsub
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr sdiff_subset,?_⟩
    have hs:=sum_sdiff hsub' (f:=w)
    rw [h,hsum] at hs
    exact add_right_cancel hs
  have hinv : ∀ S∈A,U\(U\S)=S := by
    intro S hS
    have hs := mem_powerset.mp (mem_filter.mp hS).1
    ext x
    simp only [mem_sdiff]
    constructor
    · intro h'
      by_contra hn
      exact h'.2 ⟨h'.1,hn⟩
    · intro hx
      exact ⟨hs hx,fun hh=>hh.2 hx⟩
  have heq : B.card=C.card := by
    apply card_bij (fun S _=>U\S)
    · intro S hs
      obtain ⟨ha,hmem⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hcomp S ha,fun hm=>(mem_sdiff.mp hm).2 hmem⟩
    · intro S hs T ht he
      have hS := (mem_filter.mp hs).1
      have hT := (mem_filter.mp ht).1
      have hh := congrArg (fun X=>U\X) he
      rwa [hinv S hS,hinv T hT] at hh
    · intro T ht
      obtain ⟨ha,hm⟩:=mem_filter.mp ht
      refine ⟨U\T,mem_filter.mpr ⟨hcomp T ha,mem_sdiff.mpr ⟨hu,hm⟩⟩,hinv T ha⟩
  have hb : B=U.powerset.filter (fun S=>(∑ x∈S,w x=t) ∧ u∈S) := by
    ext S
    simp [B,A,and_assoc]
  rw [←hb]
  change A.card=2*B.card
  omega
#print axioms centered_count_half
end Erdos287
