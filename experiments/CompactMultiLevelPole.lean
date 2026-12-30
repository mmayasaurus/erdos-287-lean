import CompactPartialRowContact
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

theorem den_factorization_sum_le {ι:Type*} (I:Finset ι) (r:ι→ℚ) (p E:ℕ) (hp:p.Prime)
    (h:∀ i∈I,(r i).den.factorization p≤E):
    (∑ i∈I,r i).den.factorization p≤E := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (den_factorization_add_le _ _ p hp).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))

/-- After reducing each row separately, a unique highest remaining
prime-power layer survives the entire sum. -/
theorem unique_reduced_layer_survival {ι:Type*} (I:Finset ι) (r:ι→ℚ) (p:ℕ) (hp:p.Prime)
    (i:ι) (hi:i∈I) (E:ℕ) (hE:E<(r i).den.factorization p)
    (h:∀ j∈I,j≠i→(r j).den.factorization p≤E):
    (∑ j∈I,r j).den.factorization p=(r i).den.factorization p := by
  classical
  have hrest:=den_factorization_sum_le (I.erase i) r p E hp (fun j hj=>h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))
  have he:∑ j∈I,r j=r i+∑ j∈I.erase i,r j:=by
    rw [←Finset.sum_insert (Finset.notMem_erase i I),Finset.insert_erase hi]
  rw [he]
  exact den_factorization_strict_max _ _ p hp (hrest.trans_lt hE)

/-- All exact integer sums have no unique positive maximal reduced layer. -/
theorem integer_mass_requires_tied_layer {ι:Type*} (I:Finset ι) (r:ι→ℚ) (p:ℕ) (hp:p.Prime)
    (i:ι) (hi:i∈I) (hpos:0<(r i).den.factorization p)
    (hmax:∀ j∈I,(r j).den.factorization p≤(r i).den.factorization p)
    (hs:(∑ j∈I,r j).den=1):
    ∃ j∈I,j≠i∧(r j).den.factorization p=(r i).den.factorization p := by
  classical
  by_contra! hn
  have h:=unique_reduced_layer_survival I r p hp i hi ((r i).den.factorization p-1) (by omega)
    (fun j hj hji=>by have :=hn j hj hji;have :=hmax j hj;omega)
  rw [hs,Nat.factorization_one,Finsupp.zero_apply] at h
  omega
#print axioms unique_reduced_layer_survival
#print axioms integer_mass_requires_tied_layer
end Erdos287.CompactPole
