module
public import EntropyExceptional
@[expose] public section
namespace Erdos287
open scoped BigOperators
/-- Population of a row p*j: reindex by the cofactor, and remove a
    common factor from the weights. -/
theorem row_reindex_bound (cs : Finset Nat) (p C : Nat)
    (hp : 0<p) (w v : Nat→Nat)
    (hw : ∀ j∈cs,w (p*j)=C*v j) :
    (possibleSums (cs.image (p*·)) w).card≤(possibleSums cs v).card := by
  classical
  have hi : Function.Injective (fun j : Nat=>p*j) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hp h
  have hsub : possibleSums (cs.image (p*·)) w ⊆
      possibleSums cs (fun j=>C*v j) := by
    intro n hn
    obtain ⟨s,hs,hns⟩ := Finset.mem_image.mp hn
    let t := cs.filter (fun j=>p*j∈s)
    have ht : t⊆cs := Finset.filter_subset _ _
    have he : t.image (p*·)=s := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hj).2
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hs hx)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hx⟩,rfl⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_powerset.mpr ht,?_⟩
    calc
      (∑ j∈t,C*v j) = ∑ j∈t,w (p*j) := Finset.sum_congr rfl (fun j hj=>(hw j (ht hj)).symm)
      _ = ∑ x∈t.image (p*·),w x := by
        rw [Finset.sum_image (fun a ha b hb h=>hi h)]
      _ = n := by rw [he,hns]
  exact (Finset.card_le_card hsub).trans (scaled_sum_count cs v C)

/-- A cofactor row can use its own common denominator, independent of
    the other rows. -/
theorem row_denominator_scaling (cs : Finset Nat) (p A D C : Nat)
    (hp : 0<p) (hA : A=p*D*C) (hd : ∀ j∈cs,0<j ∧ j∣D) :
    (possibleSums (cs.image (p*·)) (fun n=>A/n)).card ≤
      (possibleSums cs (fun j=>D/j)).card := by
  apply row_reindex_bound cs p C hp
  intro j hj
  obtain ⟨hpos,hdv⟩ := hd j hj
  obtain ⟨k,hk⟩ := hdv
  have he : A=(p*j)*(C*k) := by rw [hA,hk];ring
  rw [he,Nat.mul_div_cancel_left _ (Nat.mul_pos hp hpos),hk,Nat.mul_div_cancel_left _ hpos]

#print axioms row_reindex_bound
#print axioms row_denominator_scaling
end Erdos287
