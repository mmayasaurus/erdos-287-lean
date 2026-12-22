module
public import OMAInterval
public import FreshBridge
public import LucasHalf
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
/-- The recorded half-order certificate implies the two-power Pocklington
conditions; one modular exponentiation suffices. -/
theorem oma_proth (n j a fuel : Nat)
    (hn : 2 < n) (hd : 2^(j+1) ∣ n-1)
    (hb : n-1 < 2^fuel) (hmag : n < (2^(j+1))^2)
    (hh : powModFuel a n fuel ((n-1)/2) = n-1) : IsPrimeNat n := by
  have he : 2 ∣ n-1 := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hd
  have hshort : powModFuel a n fuel ((n-1)/2) ≠ 1 := by rw [hh]; omega
  have full := (lucasChecks_of_half 2 n a fuel hn he hb hh hshort).2.1
  have gcd : Nat.gcd (powModFuel a n fuel ((n-1)/2)+n-1) n = 1 := by
    rw [hh]
    have e : n-1+n-1 = (n-2)+n := by omega
    rw [e,Nat.gcd_add_self_left]
    have hnmod := Nat.mod_eq_zero_of_dvd he
    have hodd : n % 2 = 1 := by omega
    have he' : ¬ 2 ∣ n := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
    have hle := Nat.le_of_dvd (by omega : 0 < n) (Nat.gcd_dvd_right (n-2) n)
    have hdvd : Nat.gcd (n-2) n ∣ 2 := by
      have h1 := Nat.gcd_dvd_left (n-2) n
      have h2 := Nat.gcd_dvd_right (n-2) n
      have h := Nat.dvd_sub h2 h1
      have e : n-(n-2)=2 := by omega
      rwa [e] at h
    have hne : Nat.gcd (n-2) n ≠ 2 := fun e => he' (e ▸ Nat.gcd_dvd_right (n-2) n)
    have hp := Nat.gcd_pos_of_pos_right (n-2) (by omega : 0 < n)
    have hle' := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  have hprime := prime_of_two_power_modular_checks n j a fuel (by omega) hd hb hmag full gcd
  exact ⟨hprime.one_lt, fun d hd h1 h2 => by rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega⟩
#print axioms oma_proth
end Erdos287
