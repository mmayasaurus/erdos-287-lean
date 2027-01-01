import XingOddLCMExact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The concrete set of maximal odd prime powers covers Q exactly. -/
def xingMaxPowers (Y:ℕ) : Finset ℕ :=
  (xingOddLCM Y).primeFactors.image (fun p=>p^((xingOddLCM Y).factorization p))

theorem xing_actual_cover (Y v:ℕ)
    (hv:∀ q∈xingMaxPowers Y,q∣v) : xingOddLCM Y∣v := by
  apply xing_prime_power_cover _ _ (xing_odd_lcm_pos Y)
  intro p hp
  apply hv
  exact Finset.mem_image.mpr ⟨p,hp,rfl⟩

/-- A maximal target has its actual prime and log exponent as witnesses. -/
theorem xing_max_power_witness (Y q:ℕ) (hY:0<Y) (hq:q∈xingMaxPowers Y) :
    ∃ p:ℕ,p.Prime∧Odd p∧0<Nat.log p Y∧q=p^(Nat.log p Y)∧q≤Y := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hprime,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
  have hodd:Odd p := by
    obtain ⟨a,ha⟩:=xing_odd_lcm_odd Y
    by_contra hh
    have h2:2∣p:=by
      by_contra hnot
      exact hh ⟨p/2,by omega⟩
    have hz:=dvd_trans h2 hdiv
    omega
  have he:=xing_odd_lcm_exact Y p hprime hodd hY
  have hpos:0<(xingOddLCM Y).factorization p :=
    (hprime.pow_dvd_iff_le_factorization (xing_odd_lcm_pos Y).ne').mp
      (show p^1∣xingOddLCM Y by simpa using hdiv)
  exact ⟨p,hprime,hodd,by omega,by rw [he],xing_odd_lcm_power_bound Y p hprime hY⟩

#print axioms xing_actual_cover
#print axioms xing_max_power_witness
end Erdos287
