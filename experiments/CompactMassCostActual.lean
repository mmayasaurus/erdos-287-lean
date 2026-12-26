import ActualInverseDigitPool
open scoped BigOperators
namespace Erdos287

/-- Transfer the compact pool from cofactors to actual denominators.
The mass cost is controlled by the number removed and the minimum
denominator, independent of the enormous clearing denominator. -/
theorem compact_actual_mass_cost (M p a:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p) (C F:Finset ℕ) (n k:ℕ)
    (ha:0<a) (hC:∀ j∈C,0<j ∧ j<p ∧ p*j≤M ∧ a≤p*j)
    (hn:0<n) (hsize:2*k+F.card<C.card)
    (hcap:p≤1+n*(C.card-F.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k) :
    ∃ R⊆(C\F).image (fun j=>p*j),R.card≤2*k ∧
      ∀ r<p,∃ S⊆R,(∑ j∈S,Nat.lcmUpto M/j)%p=r ∧
        (∑ j∈S,(1:ℚ)/j)≤(2*k:ℕ)/(a:ℚ) := by
  classical
  have hp:Nat.Prime p:=Fact.out
  have hC':∀ j∈C,0<j ∧ j<p ∧ p*j≤M:=fun j hj=>⟨(hC j hj).1,(hC j hj).2.1,(hC j hj).2.2.1⟩
  obtain ⟨R,hR,hcard,h⟩:=actual_inverse_compact_pool M p hpM hh C F n k (Nat.lcmUpto M)
    hC' hn hsize hcap hpow (fun j hj=>Nat.div_le_self _ _)
  have hinj:Function.Injective (fun j:ℕ=>p*j):=fun i j h=>Nat.eq_of_mul_eq_mul_left hp.pos h
  refine ⟨R.image (fun j=>p*j),Finset.image_subset_image hR,?_,?_⟩
  · rwa [Finset.card_image_of_injective _ hinj]
  · intro r hr
    obtain ⟨S,hS,hs,_⟩:=h r hr
    refine ⟨S.image (fun j=>p*j),Finset.image_subset_image hS,?_,?_⟩
    · rwa [Finset.sum_image hinj.injOn]
    · rw [Finset.sum_image hinj.injOn]
      have ha':(0:ℚ)<a:=by exact_mod_cast ha
      calc
        _ ≤ ∑ j∈S,(1:ℚ)/a := Finset.sum_le_sum (by
          intro j hj
          apply one_div_le_one_div_of_le ha'
          exact_mod_cast (hC j (Finset.mem_sdiff.mp (hR (hS hj))).1).2.2.2)
        _ = (S.card:ℚ)/a := by simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply div_le_div_of_nonneg_right _ ha'.le
          exact_mod_cast (Finset.card_le_card hS).trans hcard
#print axioms compact_actual_mass_cost
end Erdos287
