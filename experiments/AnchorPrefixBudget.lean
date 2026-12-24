module
public import AnchorDisplacementLocal
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- Each denominator displaced from the reference forces at least as much
displacement at every index between it and the pivot. -/
theorem displacement_monotone_to_pivot (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hr : b=a+ys.length+t) (i j : Fin (a::ys).length)
    (hij : (i.val ≤ j.val ∧ j.val ≤ t) ∨ (t ≤ j.val ∧ j.val ≤ i.val)) :
    sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]  ≤ 
    sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val] := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.length_cons] at hi hj
  rcases hij with h|h
  · have hd := gap_index_distance (a::ys) hg i.val j.val h.1 j.isLt
    simp only [sizeExtreme,Bool.false_eq_true,↓reduceIte,List.length_cons]
    omega
  · have hd := gap_index_distance (a::ys) hg j.val i.val h.2 i.isLt
    simp only [sizeExtreme,Bool.false_eq_true,↓reduceIte,List.length_cons]
    omega

/-- The displacement budget dominates the product of one deficit and
the number of reference indices between that index and the pivot. -/
theorem displacement_rectangle_budget (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hr : b=a+ys.length+t) (i : Fin (a::ys).length) :
    (max i.val t+1-min i.val t)*
      (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val])  ≤ 
      ∑ j : Fin (a::ys).length, (sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]:Nat) := by
  classical
  let f : Fin (a::ys).length → Nat := fun j=>sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]
  let S := (Finset.univ : Finset (Fin (a::ys).length)).filter
    (fun j=>min i.val t ≤ j.val ∧ j.val ≤ max i.val t)
  have hi := i.isLt
  have htl : t<(a::ys).length := by simp;omega
  have hc : S.card = max i.val t+1-min i.val t := by
    let s : Finset (Fin (a::ys).length) := Finset.Icc ⟨min i.val t,by omega⟩ ⟨max i.val t,by omega⟩
    have hs : S=s := by
      ext j
      simp only [S,s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc,Fin.le_iff_val_le_val]
    rw [hs,Fin.card_Icc]
  change (max i.val t+1-min i.val t)*f i ≤ ∑ j,f j
  rw [←hc]
  calc
    S.card*f i = ∑ j ∈ S, f i := by simp
    _  ≤  ∑ j ∈ S, f j := by
      apply Finset.sum_le_sum
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      exact displacement_monotone_to_pivot a b ys hg t ht hr i j (by omega)
    _  ≤  _ := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
#print axioms displacement_monotone_to_pivot
#print axioms displacement_rectangle_budget
end Erdos287
