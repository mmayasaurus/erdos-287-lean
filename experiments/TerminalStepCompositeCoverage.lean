import EventuallyTerminalStepBound
import UnitStepCriterion
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- If sufficiently many prime cofactors force a small step, all
prime divisors not exceeding that polynomial bound are eliminated by
the corresponding composite residue coverage. -/
theorem terminal_step_unit_assuming_composite (t:ℕ) (ht:0<t) (d:ℕ):
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,p.Prime→p≤M→H<p→2^k≤H→343≤H→32*d≤H→
      ∀ a:ℕ,0<a→2*a≤H+1→
      ∀ Q:Finset ℕ,Q⊆Finset.Icc a H→(∀ q∈Q,q.Prime)→p<Q.card.choose d→
      (∀ q:ℕ,q.Prime→q≤2*d*H^(2*d)→q.Coprime ((Finset.Icc a H).lcm id)→
        ∀ b:ZMod (p*q),∃ A⊆Finset.Icc a H,
          ∑ j∈A,(((Finset.Icc a H).lcm id/j:ℕ):ZMod (p*q))=b)→
      integerDifferenceStep (normalizedNumeratorMenu (Finset.Icc a H)
        (fun j=>(((Finset.Icc a H).lcm id)/j:ℕ)) 0 p) 0=1 := by
  filter_upwards [eventually_terminal_step_polynomial t ht d,eventually_terminal_grid_saturation t ht] with k hbound hsat
  intro M B hM hB p H hp hpM hpH hk hH hdH a ha hh Q hQsub hQ hcount hcov
  letI:Fact p.Prime:=⟨hp⟩
  let J:=Finset.Icc a H
  let C:=J.lcm id
  let menu:=normalizedNumeratorMenu J (fun j=>(C/j:ℕ)) 0 p
  have hJ:∀ j∈J,0<j∧j<p:=by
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
    rw [normalized_cofactor_menu_equality J p hJ,zero_div]
    have hz:=hsat M B hM hB p H hp hpM hpH hk hH a ha hh
    rw [←terminal_half_lcm a H ha hh] at hz
    exact hz
  have hcop: (integerDifferenceStep menu 0).Coprime C:=normalized_step_coprime_of_full_grid menu C 0 hC hfull
  have hpos:0 < integerDifferenceStep menu 0:=by
    by_contra! h
    have he:integerDifferenceStep menu 0=0:=by omega
    rw [he] at hcop
    have hC1:C=1:=by simpa using hcop
    have hHdiv:H∣C:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    rw [hC1] at hHdiv
    have hle:=Nat.le_of_dvd (by decide : 0<1) hHdiv
    omega
  apply integer_step_unit_of_prime_avoidance menu 0 (2*d*H^(2*d)) hpos
    (hbound M B hM hB p H hp hpM hpH hk hH hdH a ha hh Q hQsub hQ hcount)
  intro q hq hqK hqdiv
  have hqC:q.Coprime C:=(hcop.of_dvd_left hqdiv)
  have hc:=hcov q hq hqK hqC
  exact (composite_coverage_avoids_step_prime J (fun j=>((C/j:ℕ):ℤ)) 0 p q hp.pos hq.one_lt 0
    (by simpa only [Int.cast_natCast] using hc)) hqdiv
#print axioms terminal_step_unit_assuming_composite
end Erdos287
