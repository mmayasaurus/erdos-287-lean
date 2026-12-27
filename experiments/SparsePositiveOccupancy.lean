import SignedRowGeneral
open scoped BigOperators
namespace Erdos287

/-- A cleared cofactor weight uses the product of all OTHER
cofactors, giving H^(r−1) rather than H^r for r carriers. -/
theorem cofactor_product_weight_bound (J:Finset ℕ) (H j:ℕ)
    (hj:j∈J) (hJ:∀ n∈J,0<n∧n≤H):
    (∏ n∈J,n)/j≤H^(J.card-1):=by
  classical
  have h:=Finset.prod_erase_mul J (fun n:ℕ=>n) hj
  rw [←h,Nat.mul_div_cancel _ (hJ j hj).1]
  calc
    _≤∏ n∈J.erase j,H:=Finset.prod_le_prod' (fun n hn=>(hJ n (Finset.mem_of_mem_erase hn)).2)
    _=H^(J.card-1):=by rw [Finset.prod_const,Finset.card_erase_of_mem hj]

theorem sparse_positive_numerator_bound (J:Finset ℕ) (H:ℕ)
    (hJ:∀ j∈J,0<j∧j≤H):
    ∑ j∈J,(∏ n∈J,n)/j≤J.card*H^(J.card-1):=by
  calc
    _≤∑ _j∈J,H^(J.card-1):=Finset.sum_le_sum (fun j hj=>cofactor_product_weight_bound J H j hj hJ)
    _=_:=by simp

/-- Pure positive row at a prime power missing from the target
grid cannot have low selected occupancy when p exceeds that
smaller product-numerator budget. -/
theorem actual_sparse_positive_row (S J:Finset ℕ) (p e H K r:ℕ)
    (hp:p.Prime) (he:0<e) (hH:0<H) (hr:0<r)
    (hJ:∀ j∈J,0<j∧j≤H) (hc:J.card≤r)
    (hRow:∀ n∈S,p^e∣n↔∃ j∈J,n=p^e*j)
    (hsub:J.image (fun j=>p^e*j)⊆S)
    (hS:∀ n∈S,0<n) (hK:¬p^e∣K) (hg:(gridMass S).den∣K)
    (hsize:r*H^(r-1)<p):J=∅:=by
  let C:=∏ n∈J,n
  have hC:0<C:=Finset.prod_pos (fun n hn=>(hJ n hn).1)
  have hJc:∀ j∈J,0<j∧j∣C:=fun j hj=>⟨(hJ j hj).1,Finset.dvd_prod_of_mem id hj⟩
  have hg':(signedGridMass S (fun _=>true)).den∣K:=by simpa [signedGridMass,gridMass] using hg
  have h:=actual_signed_row_numerator S J (fun _=>true) p e C K hp he hC hJc hRow hsub hS hK hg'
  have hd:p∣∑ j∈J,C/j:=by
    simp [changeSign,←Nat.cast_sum] at h
    exact_mod_cast h
  have hsmall:(∑ j∈J,C/j)<p:=by
    have h1:=sparse_positive_numerator_bound J H hJ
    have h2:J.card*H^(J.card-1)≤r*H^(r-1):=Nat.mul_le_mul hc (Nat.pow_le_pow_right hH (by omega))
    exact (h1.trans h2).trans_lt hsize
  have hz:(∑ j∈J,C/j)=0:=by
    by_contra hne
    exact not_le_of_gt hsmall (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hp:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC (hJc j hj).2) (hJc j hj).1
  have hh:C/j≤∑ j∈J,C/j:=Finset.single_le_sum (f:=fun j=>C/j) (fun _ _=>Nat.zero_le _) hj
  omega
#print axioms cofactor_product_weight_bound
#print axioms sparse_positive_numerator_bound
#print axioms actual_sparse_positive_row
end Erdos287
