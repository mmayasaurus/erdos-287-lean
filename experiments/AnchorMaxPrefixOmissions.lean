module
public import AnchorMaxDisplacementRectangle
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- In the dense prefix of the maximum-mass path, each omitted integer
before the reference position contributes one to its upward displacement. -/
theorem max_prefix_forbidden_count (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t  ≤  ys.length)
    (hr : b+t=a+2*ys.length) (i : Fin (a::ys).length) (hit : i.val  ≤  t)
    (O : Finset Nat) (hO : ∀ d  ∈  O, a  ≤  d ∧ d < sizeExtreme true a b (a::ys).length i.val ∧ d ∉ a::ys) :
    O.card  ≤  (a::ys)[i.val]-sizeExtreme true a b (a::ys).length i.val := by
  classical
  let xs := a::ys
  let f := sizeExtreme true a b xs.length
  have hi := i.isLt
  have hf : f i.val = a+i.val := by
    change max (a+i.val) (b-2*(ys.length-i.val)) = _
    omega
  have h0 : xs[0]'(by simp [xs])=a := rfl
  have hd := gap_index_distance xs hg 0 i.val (by omega) i.isLt
  rw [h0] at hd
  have hdom : f i.val  ≤  xs[i.val] := by rw [hf];omega
  let S : Finset (Fin xs.length) := Finset.univ.filter (fun j => j.val < i.val)
  let T := S.image (fun j => xs[j.val])
  have hs : S.card = i.val := by
    have heq : S=Finset.Iio i := by ext j; simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def]
    rw [heq,Fin.card_Iio]
  have hinj : Function.Injective (fun j : Fin xs.length => xs[j.val]) := by
    intro j k h
    have hpair := List.pairwise_iff_getElem.mp (smallGaps_ordered xs hg)
    change xs[j.val]=xs[k.val] at h
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · have hh := hpair j.val k.val j.isLt k.isLt hlt
      omega
    · have hh := hpair k.val j.val k.isLt j.isLt hlt
      omega
  have hT : T.card = i.val := by rw [Finset.card_image_of_injective _ hinj,hs]
  have hdis : Disjoint T O := by
    apply Finset.disjoint_left.mpr
    intro d hTd hOd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hTd
    exact (hO _ hOd).2.2 (List.getElem_mem _)
  have hbound : T∪O ⊆ Finset.Ico a xs[i.val] := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
      have hij := (Finset.mem_filter.mp hj).2
      have h1 := gap_index_distance xs hg j.val i.val (by omega) i.isLt
      have h2 := gap_index_distance xs hg 0 j.val (by omega) j.isLt
      rw [h0] at h2
      exact Finset.mem_Ico.mpr (by omega)
    · obtain ⟨h1,h2,_⟩ := hO d hd
      change d < f i.val at h2
      exact Finset.mem_Ico.mpr (by omega)
  have hc := Finset.card_le_card hbound
  rw [Finset.card_union_of_disjoint hdis,hT,Nat.card_Ico] at hc
  change O.card  ≤  xs[i.val]-f i.val
  rw [hf]
  
  
  omega

theorem max_prefix_forbidden_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hr : b+t=a+2*ys.length) (i : Fin (a::ys).length) (hit : i.val ≤ t)
    (O : Finset Nat) (hO : ∀ d ∈ O,a ≤ d ∧ d<sizeExtreme true a b (a::ys).length i.val ∧ d∉a::ys) :
    (t+1-i.val)*O.card ≤ ∑ j : Fin (a::ys).length,
      ((a::ys)[j.val]-sizeExtreme true a b (a::ys).length j.val:Nat) := by
  have h1 := max_prefix_forbidden_count a b ys hg t ht hr i hit O hO
  have h2 := max_displacement_rectangle_budget a b ys hg t ht hr i
  rw [max_eq_right hit,min_eq_left hit] at h2
  exact (Nat.mul_le_mul_left _ h1).trans h2
#print axioms max_prefix_forbidden_count
#print axioms max_prefix_forbidden_budget
end Erdos287
