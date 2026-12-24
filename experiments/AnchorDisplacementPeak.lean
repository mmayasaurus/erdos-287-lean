module
public import AnchorPrefixBudget
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
/-- A peak deficit of height H forces at least a triangular area:
H nearby indices have deficits at least H,H−1,...,1. -/
theorem displacement_peak_square (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (t : Nat) (ht : t ≤ ys.length)
    (hr : b=a+ys.length+t) :
    let H := a+2*t-(a::ys)[t]'(by simp;omega)
    H*H  ≤  2*(∑ j : Fin (a::ys).length,
      (sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]:Nat)) := by
  classical
  dsimp only
  let H := a+2*t-(a::ys)[t]'(by simp;omega)
  let g : Fin (a::ys).length → Nat := fun j=>sizeExtreme false a b (a::ys).length j.val-(a::ys)[j.val]
  have hdist := gap_index_distance (a::ys) hg 0 t (by omega) (by simp;omega)
  simp only [List.getElem_cons_zero] at hdist
  have hH : H ≤ t := by dsimp [H]; omega
  let S := Finset.range H
  have hj (k : Nat) (hk : k ∈ S) : t-k<(a::ys).length := by simp;omega
  let f : Nat → Fin (a::ys).length := fun k=>if hk : k ∈ S then ⟨t-k,hj k hk⟩ else ⟨0,by simp⟩
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj' he
    have hi' : i<H := Finset.mem_range.mp hi
    have hj'' : j<H := Finset.mem_range.mp hj'
    have he' := congrArg Fin.val he
    have hfi : (f i).val=t-i := by simp [f,show i∈S from hi]
    have hfj : (f j).val=t-j := by simp [f,show j∈S from hj']
    rw [hfi,hfj] at he'
    omega
  have hpoint : ∀ k ∈ S, H-k ≤ g (f k) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hdis := gap_index_distance (a::ys) hg (t-k) t (by omega) (by simp;omega)
    simp only [f,dite_eq_left hk,g,sizeExtreme,Bool.false_eq_true,↓reduceIte,List.length_cons]
    dsimp [H] at *
    omega
  have hsum : (∑ k ∈ S, (H-k)) ≤ ∑ j,g j := by
    calc
      _  ≤  ∑ k ∈ S,g (f k) := Finset.sum_le_sum hpoint
      _ = ∑ j ∈ S.image f,g j := by rw [Finset.sum_image]; exact hinj
      _  ≤  _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have htri : ∀ N : Nat, 2*(∑ k ∈ Finset.range N, (N-k))=N*(N+1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hs : (∑ k ∈ Finset.range N, (N+1-k))=(∑ k ∈ Finset.range N, (N-k))+N := by
        calc
          _ = ∑ k ∈ Finset.range N, ((N-k)+1) := Finset.sum_congr rfl (fun k hk=>by have := Finset.mem_range.mp hk;omega)
          _ = _ := by rw [Finset.sum_add_distrib];simp
      rw [hs]
      simp only [Nat.add_sub_cancel_left]
      nlinarith
  have ht' := htri H
  change H*H ≤ 2*∑ j,g j
  change (∑ k ∈ Finset.range H, (H-k)) ≤ _ at hsum
  nlinarith
#print axioms displacement_peak_square
end Erdos287
