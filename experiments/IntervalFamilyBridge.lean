module
public import Tree992Final2
public import Window
public import Mathlib.Data.List.Sort
@[expose] public section
namespace Erdos287
/-- Any ordered list inside a reference interval embeds in the interval. -/
theorem interval_sublist_of_small_gaps (xs : List Nat) (a n : Nat)
    (hg : smallGaps xs) (hb : ∀ d∈xs,a≤d ∧ d<a+n) :
    xs.Sublist (List.range' a n) := by
  apply List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
  · apply List.subperm_of_subset (smallGaps_nodup xs hg)
    intro d hd
    exact List.mem_range'_1.mpr (hb d hd)
  · exact (smallGaps_ordered xs hg).imp (fun h=>Nat.le_of_lt h)
  · exact List.pairwise_le_range' _
/-- An adjacent pair inside both endpoints of an ordered gap-two list
must contain at least one selected denominator. -/
theorem interior_pair_present (xs : List Nat) (d : Nat)
    (hg : smallGaps xs) (hl : ∃ x∈xs,x≤d) (hr : ∃ x∈xs,d+1≤x) :
    d∈xs ∨ d+1∈xs := by
  by_contra h
  push_neg at h
  obtain ⟨a,ha,ha'⟩ := hl
  obtain ⟨b,hb,hb'⟩ := hr
  apply no_internal_two_omissions xs d hg _ _ h.1 h.2
  · exact ⟨a,ha,lt_of_le_of_ne ha' (fun e=>h.1 (e ▸ ha))⟩
  · exact ⟨b,hb,lt_of_le_of_ne hb' (fun e=>h.2 (e.symm ▸ hb))⟩
/-- Whole family of endpoint pairs satisfying the same interior constraints.
No additional interval-by-interval computation is needed. -/
theorem tree992_endpoint_family (xs : List Nat) (a b : Nat)
    (ha : a∈xs) (hb : b∈xs)
    (hmin : ∀ d∈xs,a≤d) (hmax : ∀ d∈xs,d≤b)
    (hlo : 992≤a) (hleft : a≤1384) (hright : 2149≤b) (hhi : b≤2854)
    (hg : smallGaps xs) (he : numer xs=denom xs) : False := by
  have hs := interval_sublist_of_small_gaps xs 992 1863 hg (fun d hd=>by
    have hl := hmin d hd
    have hr := hmax d hd
    omega)
  have hp : ∀ d∈xs,0<d := fun d hd=>by have := hmin d hd; omega
  have hgap (x : Nat) (hx : 1384≤x) (hy : x+1≤2149) : x∈xs ∨ x+1∈xs :=
    interior_pair_present xs x hg ⟨a,ha,by omega⟩ ⟨b,hb,by omega⟩
  exact Tree992_actual xs hs hp (hgap 2148 (by decide) (by decide))
    (hgap 1902 (by decide) (by decide)) (hgap 1384 (by decide) (by decide)) he
#print axioms tree992_endpoint_family
end Erdos287
