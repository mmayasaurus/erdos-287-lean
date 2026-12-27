import EventuallyActualLCMSaturation
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- All prime powers of the raw grid are recovered if each prime's
maximal layer is recovered. In particular the raw LCM divides the
mass grid under the explicit large-layer hypothesis. -/
theorem eventually_actual_lcm_divides_grid (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p H:ℕ,0<p→p≤M→H≤p→2^k≤H→
      ∀ J:Finset ℕ,(∀ j∈J,0<j ∧ j≤H ∧ j.Coprime p)→H≤4*J.card→
      (∀ q:ℕ,q.Prime→q∣J.lcm id→8≤q^((J.lcm id).factorization q))→
      ∀ (a:ZMod p) (r:ℚ),J.lcm id∣massDifferenceGrid (cofactorMenu J p a) r := by
  filter_upwards [eventually_actual_lcm_large_layers t ht] with k h
  intro M B hM hB p H hp hpM hpH hk J hJ hN hlarge a r
  have hC:0<J.lcm id:=by
    apply Nat.pos_of_ne_zero
    simp only [ne_eq,Finset.lcm_eq_zero_iff]
    push_neg
    exact fun n hn=>(hJ n hn).1.ne'
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q e hq hd
  by_cases he:e=0
  · simp [he]
  have hqdiv:q∣J.lcm id:=(dvd_pow_self q he).trans hd
  have hemax:e≤(J.lcm id).factorization q:=(hq.pow_dvd_iff_le_factorization hC.ne').mp hd
  have hmax:q^((J.lcm id).factorization q)∣J.lcm id:=(hq.pow_dvd_iff_le_factorization hC.ne').mpr le_rfl
  have hn:¬q^((J.lcm id).factorization q+1)∣J.lcm id:=by
    rw [hq.pow_dvd_iff_le_factorization hC.ne']
    omega
  have hh:=h M B hM hB p H hp hpM hpH hk J hJ hN q ((J.lcm id).factorization q) a r hq
    (hlarge q hq hqdiv) hmax hn
  exact (pow_dvd_pow q hemax).trans hh
#print axioms eventually_actual_lcm_divides_grid
end Erdos287
