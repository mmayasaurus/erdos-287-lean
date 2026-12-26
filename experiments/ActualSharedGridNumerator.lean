import SharedGridNumerator
import ActualHighPrimeNormalization
import SharedGridFamilyPeeling
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- For a positive row with p absent from its cofactor and
complement grids, exact total mass forces the full strengthened
numerator modulus. This does not assume the prime-only test. -/
theorem actual_shared_grid_numerator (J T:Finset ℕ) (p C D:ℕ)
    (hp:p.Prime) (hC:0<C) (hD:0<D) (hpC:¬p∣C) (hpD:¬p∣D)
    (hJ:∀ j∈J,0<j ∧ j∣C)
    (hT:∀ n∈T,0<n ∧ n∣D)
    (hs:(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=1) :
    p*(C/Nat.gcd C D)∣∑ j∈J,C/j := by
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
  have hsum:(N:ℚ)/(p*C:ℕ)+y=1:=by rw [←hrow];exact hs
  have hden:((N:ℚ)/(p*C:ℕ)).den∣D:=by
    have he:(N:ℚ)/(p*C:ℕ)=1-y:=by linarith
    rw [he]
    exact (Rat.sub_den_dvd_lcm 1 y).trans (by simpa using hy)
  have hgd:Nat.gcd (p*C) D∣C:=by
    have hc:p.Coprime D:=hp.coprime_iff_not_dvd.mpr hpD
    rw [Nat.Coprime.gcd_mul_left_cancel C hc]
    exact Nat.gcd_dvd_left _ _
  have hden2:((N:ℚ)/(p*C:ℕ)).den∣(Nat.gcd (p*C) D):=by
    have hh:=Rat.den_dvd (N:ℤ) ((p*C:ℕ):ℤ)
    exact Nat.dvd_gcd (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp hh) hden
  have hdC:((N:ℚ)/(p*C:ℕ)).den∣C:=hden2.trans hgd
  have hpass:p∣N:=by
    have h:=grid_numerator_divisibility N (p*C) C (Nat.mul_pos hp.pos hC) hC (dvd_mul_left C p) hdC
    simpa [Nat.mul_div_cancel _ hC] using h
  have h:=cofactor_shared_grid_modulus N p C D 1 y 1 hp.pos hC hD (by decide) hpass hsum hy (by decide)
  simpa using h
#print axioms actual_shared_grid_numerator
end Erdos287
