import CommonCompensatedDifference
open scoped BigOperators
namespace Erdos287

/-- Two k-element prime subsets have a nonzero signed reciprocal
difference on a grid bounded by H^(2k). Clearing their union product
bounds the numerator without using the full row LCM. -/
theorem short_prime_difference (Q A B:Finset ℕ) (H k:ℕ)
    (hQ:∀ q∈Q,q.Prime ∧ q≤H) (hA:A⊆Q) (hB:B⊆Q) (hAc:A.card=k) (hBc:B.card=k)
    (hne:A≠B):
    ∃ N:ℤ,∃ D:ℕ,0<D ∧ D≤H^(2*k) ∧ N≠0 ∧ N.natAbs≤2*k*H^(2*k) ∧
      (∑ q∈A,(1:ℚ)/q)-(∑ q∈B,(1:ℚ)/q)=(N:ℚ)/D := by
  classical
  let U:=A∪B
  let D:=∏ j∈U,j
  have hU:U⊆Q:=Finset.union_subset hA hB
  have hD:0<D:=Finset.prod_pos (fun j hj=>(hQ j (hU hj)).1.pos)
  have hdiv:∀ j∈U,j∣D:=fun j hj=>Finset.dvd_prod_of_mem id hj
  have hcard:U.card≤2*k:=by
    have h:=Finset.card_union_le A B
    change (A∪B).card≤2*k
    omega
  have hH:1≤H:=by
    have hd:0<U.card:=by
      by_contra! h
      have he:U=∅:=Finset.card_eq_zero.mp (by omega)
      have hA0:A=∅:=Finset.subset_empty.mp (he ▸ Finset.subset_union_left)
      have hB0:B=∅:=Finset.subset_empty.mp (he ▸ Finset.subset_union_right)
      exact hne (hA0.trans hB0.symm)
    obtain ⟨j,hj⟩:=Finset.card_pos.mp hd
    exact (hQ j (hU hj)).1.pos.trans_le (hQ j (hU hj)).2
  have hDb:D≤H^(2*k):=by
    calc
      D≤∏ j∈U,H:=Finset.prod_le_prod' (fun j hj=>(hQ j (hU hj)).2)
      _=H^U.card:=by simp
      _≤H^(2*k):=Nat.pow_le_pow_right (by omega) hcard
  let N : ℤ :=((∑ j∈A,D/j:ℕ):ℤ)-((∑ j∈B,D/j:ℕ):ℤ)
  have hmass (S:Finset ℕ) (hS:S⊆U) :
      (∑ j∈S,(1:ℚ)/j)=((∑ j∈S,D/j:ℕ):ℚ)/(D:ℚ):=by
    simpa using cofactor_cleared_mass U S 1 D hS (by decide) hD
      (fun j hj=>⟨(hQ j (hU hj)).1.pos,hdiv j hj⟩)
  have he:(∑ q∈A,(1:ℚ)/q)-(∑ q∈B,(1:ℚ)/q)=(N:ℚ)/D:=by
    rw [hmass A Finset.subset_union_left,hmass B Finset.subset_union_right,←sub_div]
    simp only [N,Int.cast_sub,Int.cast_natCast,Nat.cast_sum,Int.cast_sum]
  have hN:N≠0:=by
    intro h
    rw [h,Int.cast_zero,zero_div] at he
    exact hne (prime_subset_mass_injective Q A B (fun q hq=>(hQ q hq).1) hA hB (sub_eq_zero.mp he))
  have hbound (S:Finset ℕ) (hS:S.card=k) : (∑ j∈S,D/j:ℕ)≤k*D:=by
    calc
      _≤∑ _∈S,D:=Finset.sum_le_sum (fun j hj=>Nat.div_le_self _ _)
      _=k*D:=by simp [hS]
  have ha:=hbound A hAc
  have hb:=hbound B hBc
  have hNbound:N.natAbs≤2*k*D:=by
    have ha':((∑ j∈A,D/j:ℕ):ℤ)≤((k*D:ℕ):ℤ):=by exact_mod_cast ha
    have hb':((∑ j∈B,D/j:ℕ):ℤ)≤((k*D:ℕ):ℤ):=by exact_mod_cast hb
    have h: |N|≤((2*k*D:ℕ):ℤ):=by
      rw [abs_le]
      dsimp only [N]
      push_cast at ha' hb' ⊢
      constructor <;> nlinarith [show (0:ℤ)≤∑ x∈A,(D:ℤ)/x by positivity,show (0:ℤ)≤∑ x∈B,(D:ℤ)/x by positivity]
    rw [←Int.natCast_natAbs] at h
    exact_mod_cast h
  exact ⟨N,D,hD,hDb,hN,hNbound.trans (Nat.mul_le_mul_left (2*k) hDb),he⟩

#print axioms short_prime_difference
end Erdos287
