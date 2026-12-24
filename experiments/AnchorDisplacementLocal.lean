module
public import AnchorDisplacement
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- A positive deficit at an index forces a positive deficit at every index
between it and the minimum-mass pivot. -/
theorem displacement_between_pivot (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hrel : b=a+ys.length+t)
    (i j : Fin (a::ys).length)
    (hij : (i.val ≤ j.val ∧ j.val ≤ t) ∨ (t ≤ j.val ∧ j.val ≤ i.val))
    (hd : (a::ys)[i.val]<sizeExtreme false a b (a::ys).length i.val) :
    (a::ys)[j.val]<sizeExtreme false a b (a::ys).length j.val  := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [List.length_cons] at hi hj
  rcases hij with h|h
  · have hdist := gap_index_distance (a::ys) hg i.val j.val h.1 j.isLt
    simp only [sizeExtreme, Bool.false_eq_true, ↓reduceIte,List.length_cons] at hd ⊢
    omega
  · have hdist := gap_index_distance (a::ys) hg j.val i.val h.2 i.isLt
    simp only [sizeExtreme, Bool.false_eq_true, ↓reduceIte,List.length_cons] at hd ⊢
    omega

theorem displacement_local (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hrel : b=a+ys.length+t)
    (K : Nat)
    (hK : (∑ i : Fin (a::ys).length, (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat))  ≤  K)
    (i : Fin (a::ys).length)
    (hd : (a::ys)[i.val]<sizeExtreme false a b (a::ys).length i.val) :
    t + (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val])  ≤  i.val+K ∧ i.val + (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val])  ≤  t+K := by
  let f : Fin (a::ys).length → Nat :=
    fun j => sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]
  let S := (Finset.univ : Finset (Fin (a::ys).length)).filter
    (fun j => min i.val t  ≤  j.val ∧ j.val  ≤  max i.val t)
  have hS : ∀ j ∈ S, 1 ≤ f j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hb : (i.val ≤ j.val ∧ j.val ≤ t) ∨ (t ≤ j.val ∧ j.val ≤ i.val) := by omega
    have hh := displacement_between_pivot a b ys hg t ht hrel i j hb hd
    change 1 ≤ sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]
    omega
  have hi := i.isLt
  have htlen : t < (a::ys).length := by simp; omega
  have hiS : i ∈ S := by simp [S]
  have hsum : S.card-1+f i ≤ K := by
    have h1 : (S.erase i).card  ≤  ∑ j ∈ S.erase i, f j := by
      calc
        (S.erase i).card = ∑ j ∈ S.erase i, (1:Nat) := by simp
        _  ≤  ∑ j ∈ S.erase i, f j := Finset.sum_le_sum (fun j hj=>hS j (Finset.mem_of_mem_erase hj))
    have h2 := Finset.sum_erase_add (s:=S) f hiS
    have h3 : (∑ j ∈ S, f j)  ≤  ∑ j, f j := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    rw [Finset.card_erase_of_mem hiS] at h1
    have hK' : (∑ j, f j) ≤ K := hK
    omega
  have hcard : S.card = max i.val t + 1 - min i.val t := by
    let s : Finset (Fin (a::ys).length) := Finset.Icc (⟨min i.val t,by omega⟩ : Fin (a::ys).length) ⟨max i.val t,by omega⟩
    have hss : S=s := by
      ext j
      simp only [S,s,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc,Fin.le_iff_val_le_val]
    rw [hss,Fin.card_Icc]
  rw [hcard] at hsum
  change max i.val t + 1 - min i.val t - 1 + (sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]) ≤ K at hsum
  omega
#print axioms displacement_between_pivot
#print axioms displacement_local
end Erdos287
