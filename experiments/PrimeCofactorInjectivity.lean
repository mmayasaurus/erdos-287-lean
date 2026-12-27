import TerminalRowLCMSaturation
open scoped BigOperators
namespace Erdos287

/-- Pairwise distinct prime denominators have injective subset masses.
Use the product of the enclosing prime pool and reduce modulo a prime
on which the two subset choices differ. -/
theorem prime_subset_mass_injective (Q A B:Finset ℕ)
    (hQ:∀ q∈Q,q.Prime) (hA:A⊆Q) (hB:B⊆Q)
    (he:∑ q∈A,(1:ℚ)/q=∑ q∈B,(1:ℚ)/q) : A=B := by
  classical
  let C:=∏ q∈Q,q
  have hC:0<C:=Finset.prod_pos (fun q hq=>(hQ q hq).pos)
  have hdiv:∀ j∈Q,j∣C:=fun j hj=>Finset.dvd_prod_of_mem id hj
  have hmass (S:Finset ℕ) (hS:S⊆Q) :
      (∑ j∈S,(1:ℚ)/j)=((∑ j∈S,C/j:ℕ):ℚ)/(C:ℚ):=by
    simpa using cofactor_cleared_mass Q S 1 C hS (by decide) hC
      (fun j hj=>⟨(hQ j hj).pos,hdiv j hj⟩)
  rw [hmass A hA,hmass B hB] at he
  have hnum:(∑ j∈A,C/j:ℕ)=∑ j∈B,C/j:=by
    have hh:= (div_left_inj₀ (by positivity : (C:ℚ)≠0)).mp he
    exact_mod_cast hh
  have hcontra (X Y:Finset ℕ) (hX:X⊆Q) (hY:Y⊆Q)
      (hXY:(∑ j∈X,C/j:ℕ)=∑ j∈Y,C/j) (q:ℕ) (hqX:q∈X) (hqY:q∉Y):False:=by
    have hq:=hQ q (hX hqX)
    have hunit:¬q∣C/q:=by
      have hEq:C=q*(∏ j∈Q.erase q,j):=(Finset.mul_prod_erase Q id (hX hqX)).symm
      have he:C/q=∏ j∈Q.erase q,j:=by rw [hEq,Nat.mul_div_cancel_left _ hq.pos]
      rw [he]
      intro hd
      have hno:∀ j∈Q.erase q,¬q∣j:=by
        intro j hj hd
        exact (Finset.ne_of_mem_erase hj) ((Nat.prime_dvd_prime_iff_eq hq (hQ j (Finset.mem_of_mem_erase hj))).mp hd).symm
      generalize Q.erase q=K at hno hd
      induction K using Finset.induction_on with
      | empty=>exact hq.not_dvd_one (by simpa using hd)
      | @insert j K hj ih =>
        rw [Finset.prod_insert hj] at hd
        rcases hq.dvd_mul.mp hd with h|h
        · exact hno j (Finset.mem_insert_self _ _) h
        · exact ih (fun j hj=>hno j (Finset.mem_insert_of_mem hj)) h
    have hother:∀ j∈Q,j≠q→q∣C/j:=by
      intro j hj hjq
      have hpj:=hQ j hj
      have hmul:(C/j)*j=C:=Nat.div_mul_cancel (hdiv j hj)
      have hqmul:q∣(C/j)*j:=by rw [hmul];exact hdiv q (hX hqX)
      rcases hq.dvd_mul.mp hqmul with h|h
      · exact h
      · exact False.elim (hjq ((Nat.prime_dvd_prime_iff_eq hq hpj).mp h).symm)
    have hYdiv:q∣∑ j∈Y,C/j:=Finset.dvd_sum (fun j hj=>hother j (hY hj) (by intro h;subst j;contradiction))
    have hXdiv:q∣∑ j∈X,C/j:=hXY.symm ▸ hYdiv
    have hrest:q∣∑ j∈X.erase q,C/j:=Finset.dvd_sum
      (fun j hj=>hother j (hX (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj))
    have heq:=Finset.add_sum_erase X (fun j=>C/j) hqX
    rw [←heq] at hXdiv
    exact hunit ((Nat.dvd_add_iff_left hrest).mpr hXdiv)
  apply Finset.Subset.antisymm
  · intro q hq
    by_contra hn
    exact hcontra A B hA hB hnum q hq hn
  · intro q hq
    by_contra hn
    exact hcontra B A hB hA hnum.symm q hq hn

#print axioms prime_subset_mass_injective
end Erdos287
