import SparsePositiveOccupancy
open scoped BigOperators
namespace Erdos287

theorem sparse_signed_numerator_abs_bound (J:Finset ℕ) (pos:ℕ→Bool) (p e H:ℕ)
    (hJ:∀ j∈J,0<j∧j≤H):
    |∑ j∈J,changeSign (pos (p^e*j))*((∏ n∈J,n)/j:ℕ)|≤(J.card*H^(J.card-1):ℕ):=by
  have h:=Finset.abs_sum_le_sum_abs (f:=fun j=>changeSign (pos (p^e*j))*((∏ n∈J,n)/j:ℕ)) J
  have he:∀ j∈J,|changeSign (pos (p^e*j))*((∏ n∈J,n)/j:ℕ)|=((∏ n∈J,n)/j:ℕ):=by
    intro j hj
    rw [abs_mul]
    cases pos (p^e*j) <;> simp [changeSign,abs_of_nonneg (Int.ofNat_nonneg _)] <;> positivity
  rw [Finset.sum_congr rfl he,←Nat.cast_sum] at h
  exact h.trans (by exact_mod_cast sparse_positive_numerator_bound J H hJ)

/-- Arbitrary bounded support: a sufficiently large prime forces
an exactly zero signed row numerator, not just modular zero. -/
theorem actual_sparse_signed_numerator_zero (S J:Finset ℕ) (pos:ℕ→Bool)
    (p e H K r:ℕ) (hp:p.Prime) (he:0<e) (hH:0<H)
    (hJ:∀ j∈J,0<j∧j≤H) (hc:J.card≤r)
    (hRow:∀ n∈S,p^e∣n↔∃ j∈J,n=p^e*j)
    (hsub:J.image (fun j=>p^e*j)⊆S)
    (hS:∀ n∈S,0<n) (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K)
    (hsize:r*H^(r-1)<p):
    ∑ j∈J,changeSign (pos (p^e*j))*((∏ n∈J,n)/j:ℕ)=0:=by
  let C:=∏ n∈J,n
  have hC:0<C:=Finset.prod_pos (fun n hn=>(hJ n hn).1)
  have hJc:∀ j∈J,0<j∧j∣C:=fun j hj=>⟨(hJ j hj).1,Finset.dvd_prod_of_mem id hj⟩
  let N:ℤ:=∑ j∈J,changeSign (pos (p^e*j))*(C/j:ℕ)
  have hd:(p:ℤ)∣N:=actual_signed_row_numerator S J pos p e C K hp he hC hJc hRow hsub hS hK hg
  have hab:|N|≤(J.card*H^(J.card-1):ℕ):=sparse_signed_numerator_abs_bound J pos p e H hJ
  have hle:J.card*H^(J.card-1)≤r*H^(r-1):=Nat.mul_le_mul hc (Nat.pow_le_pow_right hH (by omega))
  have hsmall:|N|<(p:ℤ):=hab.trans_lt (by exact_mod_cast hle.trans_lt hsize)
  obtain ⟨k,hk⟩:=hd
  rw [hk,abs_mul,abs_of_nonneg (Int.ofNat_nonneg p)] at hsmall
  have hp0:(0:ℤ)<p:=by exact_mod_cast hp.pos
  have hk0:|k|=0:=by
    by_contra hh
    have hk1:1≤|k|:=by have h:=abs_nonneg k;omega
    nlinarith
  change N=0
  simp [hk,abs_eq_zero.mp hk0]
#print axioms sparse_signed_numerator_abs_bound
#print axioms actual_sparse_signed_numerator_zero
end Erdos287
