import DescendingPowerProtection
open scoped BigOperators
namespace Erdos287

/-- In the opposite ascending sweep, if all prime-power factors
of a cofactor already lie below the current threshold, the
denominator belongs to the refined universal grid. -/
theorem ascending_grid_eligible (X p j c:ℕ) (hp:p.Prime)
    (hc:0<c) (hcop:c.Coprime p)
    (hPow:p^j≤X) (hcof:∀ q k:ℕ,q.Prime→q^k∣c→q^k≤X) :
    p^j*c∣Nat.lcmUpto X := by
  have hC:c∣Nat.lcmUpto X := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro q k hq hqd
    apply Finset.dvd_lcm
    exact Finset.mem_Icc.mpr ⟨pow_pos hq.pos _,hcof q k hq hqd⟩
  have hpD:p^j∣Nat.lcmUpto X :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hPow⟩)
  exact (hcop.symm.pow_left j).mul_dvd_of_dvd_of_dvd hpD hC

/-- At the new prime-power level p^j, exactly one digit was
introduced if p^j is the next threshold. A cofactor not divisible
by p gives a denominator dividing LCM(P) but not LCM(P−1). -/
theorem ascending_layer_exact (p j c:ℕ) (hp:p.Prime) (hj:0<j)
    (hc:0<c) (hcop:c.Coprime p)
    (hcof:∀ q k:ℕ,q.Prime→q^k∣c→q^k≤p^j) :
    p^j*c∣Nat.lcmUpto (p^j) ∧ ¬p^j*c∣Nat.lcmUpto (p^j-1) := by
  refine ⟨ascending_grid_eligible (p^j) p j c hp hc hcop le_rfl hcof,?_⟩
  intro h
  have hd:p^j∣Nat.lcmUpto (p^j-1):=(dvd_mul_right _ _).trans h
  have he: j≤(Nat.lcmUpto (p^j-1)).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).mp hd
  rw [Nat.factorization_lcmUpto _ hp] at he
  have hp0:0<p^j:=pow_pos hp.pos _
  have hp1:1<p^j:=one_lt_pow₀ hp.one_lt hj.ne'
  have hle := Nat.pow_le_of_le_log (by omega : p^j-1≠0) he
  omega
#print axioms ascending_grid_eligible
#print axioms ascending_layer_exact
end Erdos287
