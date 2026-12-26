import ResidualGridFromCongruence
import JointPrimeProduct
open scoped BigOperators
namespace Erdos287

/-- Pairwise distinct prime-power divisibilities combine into
one exact product divisibility. -/
theorem watched_prime_power_product_dvd (P:Finset ℕ) (h:ℕ→ℕ) (n:ℕ)
    (hp:∀ p∈P,p.Prime) (hd:∀ p∈P,p^h p∣n) :
    (∏ p∈P,p^h p)∣n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    rw [Finset.prod_insert hpP]
    have hprime:=hp p (Finset.mem_insert_self p P)
    have hcop:(p^h p).Coprime (∏ q∈P,q^h q):=by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne:p≠q:=fun he=>hpP (he ▸ hq)
      exact (((Nat.coprime_primes hprime (hp q (Finset.mem_insert_of_mem hq))).mpr hne).pow_left _).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd (hd p (Finset.mem_insert_self p P))
      (ih (fun q hq=>hp q (Finset.mem_insert_of_mem hq)) (fun q hq=>hd q (Finset.mem_insert_of_mem hq)))

/-- The product of the watched full-precision primes divides
the common denominator, yielding the exact residual grid. -/
theorem watched_residual_grid (P S:Finset ℕ) (M:ℕ)
    (hp:∀ p∈P,p.Prime) (hS:∀ n∈S,0<n ∧ n≤M)
    (hpass:∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) :
    let C:=∏ p∈P,p^Nat.log p M
    let D:=Nat.lcmUpto M/C
    0<D ∧ ∃ n:ℤ,(∑ d∈S,(1:ℚ)/d)=(n:ℚ)/D := by
  classical
  let C:=∏ p∈P,p^Nat.log p M
  let D:=Nat.lcmUpto M/C
  have hC:0<C:=Finset.prod_pos (fun p hpP=>pow_pos (hp p hpP).pos _)
  have hc:C∣Nat.lcmUpto M:=by
    apply watched_prime_power_product_dvd P (fun p=>Nat.log p M) _ hp
    intro p hpP
    by_cases hM:M=0
    · subst M;simp
    have hpos:0<p^Nat.log p M:=pow_pos (hp p hpP).pos _
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpos,Nat.pow_log_le_self p hM⟩)
  have he:C*D=Nat.lcmUpto M:=by rw [Nat.mul_comm];exact Nat.div_mul_cancel hc
  have hD:0<D:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hc) hC
  exact ⟨hD,residual_grid_from_cleared_sum S M C D hC hD he hS (watched_prime_power_product_dvd P (fun p=>Nat.log p M) _ hp hpass)⟩
#print axioms watched_prime_power_product_dvd
#print axioms watched_residual_grid
end Erdos287
