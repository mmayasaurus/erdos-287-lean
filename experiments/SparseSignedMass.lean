import SparseSignedExact
open scoped BigOperators
namespace Erdos287

/-- Exhaustive signed cofactor numerator identity works for any
finite cardinality. -/
theorem signed_row_mass_identity (J:Finset ℕ) (pos:ℕ→Bool) (p e C:ℕ)
    (hp:p.Prime) (hC:0<C) (hJ:∀ j∈J,0<j∧j∣C):
    signedGridMass (J.image (fun j=>p^e*j)) pos=
      ((∑ j∈J,changeSign (pos (p^e*j))*(C/j:ℕ):ℤ):ℚ)/(p^e*C:ℕ):=by
  classical
  have hpow:0<p^e:=pow_pos hp.pos _
  unfold signedGridMass
  rw [Finset.sum_image (show Set.InjOn (fun j:ℕ=>p^e*j) ↑J from fun a ha b hb h=>Nat.eq_of_mul_eq_mul_left hpow h)]
  rw [Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hj0,hjd⟩:=hJ j hj
  have hdiv:((C/j:ℕ):ℚ)*j=C:=by exact_mod_cast Nat.div_mul_cancel hjd
  have hdiv2:((C:ℤ)/j:ℤ)*(j:ℤ)=C:=by exact_mod_cast Nat.div_mul_cancel hjd
  have hdiv3:(((C:ℤ)/(j:ℤ):ℤ):ℚ)*(j:ℚ)=C:=by exact_mod_cast hdiv2
  have hq0:(j:ℚ)≠0:=by exact_mod_cast hj0.ne'
  have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
  have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
  cases hpos:pos (p^e*j) <;> simp [changeSign,hpos] <;> push_cast <;> field_simp <;> nlinarith

/-- Full generalization of exact three-carrier cancellation to
any number of carriers r under the product bound. -/
theorem actual_sparse_signed_mass_zero (S J:Finset ℕ) (pos:ℕ→Bool)
    (p e H K r:ℕ) (hp:p.Prime) (he:0<e) (hH:0<H)
    (hJ:∀ j∈J,0<j∧j≤H) (hc:J.card≤r)
    (hRow:∀ n∈S,p^e∣n↔∃ j∈J,n=p^e*j)
    (hsub:J.image (fun j=>p^e*j)⊆S)
    (hS:∀ n∈S,0<n) (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K)
    (hsize:r*H^(r-1)<p):
    signedGridMass (J.image (fun j=>p^e*j)) pos=0:=by
  let C:=∏ n∈J,n
  have hC:0<C:=Finset.prod_pos (fun n hn=>(hJ n hn).1)
  have hJc:∀ j∈J,0<j∧j∣C:=fun j hj=>⟨(hJ j hj).1,Finset.dvd_prod_of_mem id hj⟩
  rw [signed_row_mass_identity J pos p e C hp hC hJc,actual_sparse_signed_numerator_zero S J pos p e H K r hp he hH hJ hc hRow hsub hS hK hg hsize]
  simp
#print axioms signed_row_mass_identity
#print axioms actual_sparse_signed_mass_zero
end Erdos287
