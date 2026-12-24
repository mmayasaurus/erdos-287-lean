module
public import AnchorDisplacementLocal
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Every forbidden site after the minimum-mass reference denominator
costs at least one unit of displacement in the dense suffix. -/
theorem suffix_forbidden_count (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b=a+ys.length+t)
    (i : Fin (a::ys).length) (hit : t ≤ i.val)
    (O : Finset Nat)
    (hO : ∀ d ∈ O, sizeExtreme false a b (a::ys).length i.val < d ∧ d ≤ b ∧ d ∉ a::ys) :
    O.card ≤ sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val] := by
  classical
  let xs := a::ys
  let f := sizeExtreme false a b xs.length
  have hi := i.isLt
  have hlast : xs[ys.length]'(by simp [xs])=b := by
    have h := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa [xs] using h.trans hm
  have hf : f i.val = b-(ys.length-i.val) := by
    change min (a+2*i.val) (b-(ys.length-i.val)) = _
    simp only [xs,List.length_cons] at hi
    omega
  have hd := gap_index_distance xs hg i.val ys.length (by simp [xs] at hi;omega) (by simp [xs])
  rw [hlast] at hd
  have hdom : xs[i.val] ≤ f i.val := by rw [hf];omega
  -- Instead of assuming i isn't the endpoint, use the strictly greater filter.
  let S : Finset (Fin xs.length) := Finset.univ.filter (fun j => i.val<j.val)
  let T := S.image (fun j => xs[j.val])
  have hs : S.card = ys.length-i.val := by
    have heq : S=Finset.Ioi i := by ext j; simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ioi,Fin.lt_def]
    rw [heq,Fin.card_Ioi]
    rfl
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
  have hT : T.card = ys.length-i.val := by rw [Finset.card_image_of_injective _ hinj,hs]
  have hdis : Disjoint T O := by
    apply Finset.disjoint_left.mpr
    intro d hTd hOd
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hTd
    exact (hO _ hOd).2.2 (List.getElem_mem _)
  have hbound : T∪O ⊆ Finset.Icc (xs[i.val]+1) b := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
      have hij := (Finset.mem_filter.mp hj).2
      have h1 := gap_index_distance xs hg i.val j.val (by omega) j.isLt
      have hj' := j.isLt
      have h2 := gap_index_distance xs hg j.val ys.length (by simp [xs] at hj';omega) (by simp [xs])
      rw [hlast] at h2
      exact Finset.mem_Icc.mpr (by omega)
    · obtain ⟨h1,h2,_⟩ := hO d hd
      change f i.val<d at h1
      exact Finset.mem_Icc.mpr (by omega)
  have hc := Finset.card_le_card hbound
  rw [Finset.card_union_of_disjoint hdis,hT,Nat.card_Icc] at hc
  change O.card ≤ f i.val-xs[i.val]
  rw [hf]
  omega
/-- A collection of forbidden sites in the suffix forces a rectangular
lower bound for the aggregate displacement across earlier suffix indices. -/
theorem suffix_forbidden_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b=a+ys.length+t)
    (J : Finset (Fin (a::ys).length)) (O : Finset Nat)
    (hJ : ∀ i ∈ J, t ≤ i.val)
    (hO : ∀ i ∈ J, ∀ d ∈ O,
      sizeExtreme false a b (a::ys).length i.val < d ∧ d ≤ b ∧ d ∉ a::ys) :
    J.card*O.card ≤ ∑ i : Fin (a::ys).length,
      (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat) := by
  classical
  calc
    J.card*O.card = ∑ i ∈ J, O.card := by simp
    _ ≤ ∑ i ∈ J, (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat) :=
      Finset.sum_le_sum (fun i hi=>suffix_forbidden_count a b ys hg hm t ht hr i (hJ i hi) O (hO i hi))
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ J)
#print axioms suffix_forbidden_count
#print axioms suffix_forbidden_budget
end Erdos287
