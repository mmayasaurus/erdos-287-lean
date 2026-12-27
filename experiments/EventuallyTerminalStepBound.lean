import NormalizedCofactorMenuEquality
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- In a tall terminal row, the integer gcd of numerator differences
has a polynomial bound as soon as enough prime cofactors are present
to force a collision of k-subsets. No hypothesized gcd coprimality
remains, because the full denominator saturation supplies it. -/
theorem eventually_terminal_step_polynomial (t:ℕ) (ht:0<t) (d:ℕ):
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→343≤H→32*d≤H→
      ∀ a:ℕ,0<a→2*a≤H+1→
      ∀ Q:Finset ℕ,Q⊆Finset.Icc a H→(∀ q∈Q,q.Prime)→p<Q.card.choose d→
      integerDifferenceStep (normalizedNumeratorMenu (Finset.Icc a H)
        (fun j=>(((Finset.Icc a H).lcm id)/j:ℕ)) 0 p) 0≤2*d*H^(2*d) := by
  filter_upwards [eventually_terminal_grid_saturation t ht,eventually_general_height_targets t ht] with k hsat hcov
  intro M B hM hB p H hp hpM hpH hk hH hdH a ha hh Q hQsub hQ hcount
  letI:Fact p.Prime:=⟨hp⟩
  let J:=Finset.Icc a H
  let C:=J.lcm id
  let menu:=normalizedNumeratorMenu J (fun j=>(C/j:ℕ)) 0 p
  have hJ:∀ j∈J,0<j∧j≤H:=by
    intro j hj
    have h:=Finset.mem_Icc.mp hj
    omega
  have hC:0<C:=by
    apply Nat.pos_of_ne_zero
    unfold C
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun j hj=>(hJ j hj).1.ne'
  have hfull:massDifferenceGrid (menu.image (fun z:ℤ=>(z:ℚ)/C)) ((0:ℚ)/C)=C:=by
    unfold menu C
    rw [normalized_cofactor_menu_equality J p (fun j hj=>⟨(hJ j hj).1,(hJ j hj).2.trans_lt hpH⟩),zero_div]
    have hz:=hsat M B hM hB p H hp hpM hpH hk hH a ha hh
    rw [←terminal_half_lcm a H ha hh] at hz
    exact hz
  have hcop: (integerDifferenceStep menu 0).Coprime C:=normalized_step_coprime_of_full_grid menu C 0 hC hfull
  apply actual_normalized_prime_collision J Q p H d hQsub hJ hpH hQ hcount _ 0 hcop
  intro X Y hX hY hXc hYc r
  apply hcov M B hM hB p H hp.pos hpM hpH.le hk (J\(X∪Y))
  · intro j hj
    have h:=hJ j (Finset.mem_sdiff.mp hj).1
    exact ⟨h.1,h.2,(hp.coprime_iff_not_dvd.mpr (fun hdiv=>not_le_of_gt (h.2.trans_lt hpH) (Nat.le_of_dvd h.1 hdiv))).symm⟩
  · have hsub:X∪Y⊆J:=Finset.union_subset (hX.trans hQsub) (hY.trans hQsub)
    have hcard:=Finset.card_sdiff_add_card_eq_card hsub
    have hc:=Finset.card_union_le X Y
    have hJcard:H≤2*J.card:=by unfold J;rw [Nat.card_Icc];omega
    omega

#print axioms eventually_terminal_step_polynomial
end Erdos287
