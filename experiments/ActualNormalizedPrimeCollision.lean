import SmallPrimeSubsetDifference
open scoped BigOperators
namespace Erdos287

/-- A pair of equal local inverse residues can be extended to two
actual normalized mass menu entries with a short rational difference.
The integer difference gcd is then polynomially bounded if coprime
to the raw row LCM. -/
theorem actual_normalized_prime_collision (J Q:Finset ℕ) (p H k:ℕ) [Fact p.Prime]
    (hQJ:Q⊆J) (hJ:∀ q∈J,0<q ∧ q≤H) (hpH:H<p)
    (hQ:∀ q∈Q,q.Prime) (hc:p<Q.card.choose k)
    (hcover:∀ A B:Finset ℕ,A⊆Q→B⊆Q→A.card=k→B.card=k→
      ∀ a:ZMod p,∃ T⊆J\(A∪B),∑ j∈T,(j:ZMod p)⁻¹=a)
    (r:ℤ)
    (hcop:(integerDifferenceStep (normalizedNumeratorMenu J (fun j=>((J.lcm id)/j:ℕ)) 0 p) r).Coprime (J.lcm id)) :
    integerDifferenceStep (normalizedNumeratorMenu J (fun j=>((J.lcm id)/j:ℕ)) 0 p) r
      ≤2*k*H^(2*k) := by
  classical
  let C:=J.lcm id
  let w:=fun j:ℕ=>((C/j:ℕ):ℤ)
  have hp:0<p:=(Fact.out:Nat.Prime p).pos
  have hC:0<C:=by
    apply Nat.pos_of_ne_zero
    unfold C
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun j hj=>(hJ j hj).1.ne'
  obtain ⟨A,B,hA,hB,hAc,hBc,hres,hneq⟩:=prime_cofactor_collision Q p k hp hQ hc
  have hAB:A≠B:=by intro h;subst B;exact hneq rfl
  obtain ⟨N,D,hD,hDb,hN,hNb,hshort⟩:=short_prime_difference Q A B H k
    (fun q hq=>⟨hQ q hq,(hJ q (hQJ hq)).2⟩) hA hB hAc hBc hAB
  obtain ⟨T,hT,hAs,hBs,hpres⟩:=common_modular_compensation J A B p
    (fun j=>(j:ZMod p)⁻¹) 0 (hA.trans hQJ) (hB.trans hQJ) hres
    (hcover A B hA hB hAc hBc)
  have hT':T⊆J:=hT.trans Finset.sdiff_subset
  have hX:A∪T⊆J:=Finset.union_subset (hA.trans hQJ) hT'
  have hY:B∪T⊆J:=Finset.union_subset (hB.trans hQJ) hT'
  have hweight:∀ j∈J,((C/j:ℕ):ZMod p)=(C:ZMod p)*(j:ZMod p)⁻¹:=by
    intro j hj
    have hd:j∣C:=Finset.dvd_lcm hj
    apply (eq_mul_inv_iff_mul_eq₀ ?_).2
    · rw [←Nat.cast_mul,Nat.div_mul_cancel hd]
    · intro h
      have hv:=congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt ((hJ j hj).2.trans_lt hpH),ZMod.val_zero] at hv
      exact (hJ j hj).1.ne' hv
  have hdiv (X:Finset ℕ) (hX:X⊆J) (hs:∑ j∈X,(j:ZMod p)⁻¹=0) :
      (p:ℤ)∣∑ j∈X,w j:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [w,Int.cast_sum,Int.cast_natCast]
    rw [Finset.sum_congr rfl (fun j hj=>hweight j (hX hj)),←Finset.mul_sum,hs,mul_zero]
  obtain ⟨u,hu⟩:=hdiv (A∪T) hX hAs
  obtain ⟨v,hv⟩:=hdiv (B∪T) hY hBs
  have hu':u∈normalizedNumeratorMenu J w 0 p:=normalized_menu_mem J _ w 0 p u (by exact_mod_cast hp.ne') hX (by simpa using hu)
  have hv':v∈normalizedNumeratorMenu J w 0 p:=normalized_menu_mem J _ w 0 p v (by exact_mod_cast hp.ne') hY (by simpa using hv)
  have hmass (S:Finset ℕ) (hS:S⊆J):
      (∑ j∈S,(1:ℚ)/j)=((∑ j∈S,w j:ℤ):ℚ)/(C:ℚ):=by
    simpa only [Nat.one_mul,Int.cast_sum, w, Int.cast_natCast,Nat.cast_sum] using
      cofactor_cleared_mass J S 1 C hS (by decide) hC (fun j hj=>⟨(hJ j hj).1,Finset.dvd_lcm hj⟩)
  rw [hmass A (hA.trans hQJ),hmass B (hB.trans hQJ),←sub_div] at hshort
  have hh:=hpres w
  have hnum:(p:ℤ)*(u-v)=(∑ j∈A,w j)-(∑ j∈B,w j):=by linarith
  have hq:(u-v:ℚ)/(C:ℚ)=(N:ℚ)/((p*D:ℕ):ℚ):=by
    have he:((p:ℚ)*(u-v:ℚ))=((∑ j∈A,w j:ℤ):ℚ)-((∑ j∈B,w j:ℤ):ℚ):=by exact_mod_cast hnum
    rw [←he] at hshort
    push_cast
    field_simp at hshort ⊢
    nlinarith
  exact (int_step_small_bound _ r u v N C (p*D) hu' hv' hC (Nat.mul_pos hp hD) hq hN hcop).trans hNb
#print axioms actual_normalized_prime_collision
end Erdos287
