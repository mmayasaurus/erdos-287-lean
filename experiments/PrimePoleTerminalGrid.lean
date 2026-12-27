import HaloChainExact
open scoped BigOperators
namespace Erdos287

/-- Extend prime-pole exclusion from exact unit mass to an arbitrary
target grid with denominator coprime to the prime. -/
theorem prime_pole_target_grid (J T:Finset ℕ) (p C D K:ℕ) (t:ℚ)
    (hp:p.Prime) (hC:0<C) (hD:0<D)
    (hpD:¬p∣D) (hpK:¬p∣K)
    (hJ:∀ j∈J,0<j∧j∣C)
    (hT:∀ n∈T,0<n∧n∣D)
    (ht:t.den∣K)
    (hs:(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=t)
    (hsmall:(∑ j∈J,C/j)<p):J=∅:=by
  let N:=∑ j∈J,C/j
  let y:=∑ n∈T,(1:ℚ)/n
  have hy:y.den∣D:=by
    apply sum_den_dvd_common
    intro n hn
    have h:=Rat.den_dvd (1:ℤ) (n:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((1:ℚ)/n).den∣n).trans (hT n hn).2
  have hrow:(∑ j∈J,(1:ℚ)/(p*j:ℕ))=(N:ℚ)/(p*C:ℕ):=by
    dsimp [N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have h:=hJ j hj
    have hEq:((C/j:ℕ):ℚ)*(j:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel h.2
    have hj0:(j:ℚ)≠0:=by exact_mod_cast h.1.ne'
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    nlinarith [hEq]
  have hsum:(N:ℚ)/(p*C:ℕ)+y=t:=by rw [←hrow];exact hs
  have hden:((N:ℚ)/(p*C:ℕ)).den∣Nat.lcm K D:=by
    have he:(N:ℚ)/(p*C:ℕ)=t-y:=by linarith
    rw [he]
    exact (Rat.sub_den_dvd_lcm t y).trans (Nat.lcm_dvd (ht.trans (Nat.dvd_lcm_left _ _)) (hy.trans (Nat.dvd_lcm_right _ _)))
  have hc:p.Coprime (Nat.lcm K D):=by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact (hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul K D))).elim hpK hpD
  have hgd:Nat.gcd (p*C) (Nat.lcm K D)∣C:=by
    rw [Nat.Coprime.gcd_mul_left_cancel C hc]
    exact Nat.gcd_dvd_left _ _
  have hden2:((N:ℚ)/(p*C:ℕ)).den∣Nat.gcd (p*C) (Nat.lcm K D):=by
    have hh:=Rat.den_dvd (N:ℤ) ((p*C:ℕ):ℤ)
    exact Nat.dvd_gcd (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp hh) hden
  have hpass:p∣N:=by
    have h:=grid_numerator_divisibility N (p*C) C (Nat.mul_pos hp.pos hC) hC (dvd_mul_left C p) (hden2.trans hgd)
    simpa [Nat.mul_div_cancel _ hC] using h
  have hzero:N=0:=by
    by_contra! hne
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpass)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hpos:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC (hJ j hj).2) (hJ j hj).1
  have hh:C/j≤N:=Finset.single_le_sum (f:=fun j=>C/j) (fun _ _=>Nat.zero_le _) hj
  omega

#print axioms prime_pole_target_grid
end Erdos287
