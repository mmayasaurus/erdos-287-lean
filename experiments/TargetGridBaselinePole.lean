import TargetGridData
import TargetGridUniquePole
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tg_base_prime_mem : 367∈tgBase := by decide +kernel

theorem tg_base_lcm_pole : ¬ 367∣∑ n∈tgBase,Nat.lcmUpto 730/n := by
  have hp:Nat.Prime 367:=by norm_num
  have hS : ∀ n∈tgBase,0 < n∧n ≤ 730 := by
    intro n hn
    have h: n∈Finset.Icc 150 730:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hn).1).1
    exact ⟨by have := (Finset.mem_Icc.mp h).1;omega,(Finset.mem_Icc.mp h).2⟩
  apply unique_prime_nonzero_sum tgBase (Nat.lcmUpto 730) 367 367 tg_base_prime_mem
  · intro n hn hne
    have hnot : ¬ 367∣n := by
      rintro ⟨k,hk⟩
      have hpos := (hS n hn).1
      have hle := (hS n hn).2
      have hk1:k=1:=by omega
      exact hne (by simpa [hk1] using hk)
    have hval:n.factorization 367=0:=Nat.factorization_eq_zero_of_not_dvd hnot
    have hlog:Nat.log 367 730=1:=by decide
    have h:=protected_lcm_weight_dvd 730 367 n 0 hp (hS n hn) (by omega)
    simpa [hlog] using h
  · have hlog:Nat.log 367 730=1:=by decide
    have h:Nat.lcmUpto 730/367^Nat.log 367 730=Nat.lcmUpto 730/367:=by rw [hlog,pow_one]
    have hh:=protected_lcm_unit 730 367 hp
    rw [h] at hh
    intro hdiv
    exact hh ((ZMod.natCast_eq_zero_iff _ _).2 hdiv)

#print axioms tg_base_lcm_pole
end Erdos287
