module

public import PrimePair
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A single large power of two certifies primality if it exceeds the square-root threshold. -/
theorem prime_of_two_power_modular_checks
    (n j a fuel : Nat) (hn : 1 < n)
    (hd : 2^(j+1) ∣ n-1) (hb : n-1 < 2^fuel)
    (hmag : n < (2^(j+1))^2)
    (hfull : powModFuel a n fuel (n-1) = 1)
    (hshort : Nat.gcd (powModFuel a n fuel ((n-1)/2)+n-1) n = 1) :
    n.Prime := by
  by_contra H
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hrd : r ∣ n := Nat.minFac_dvd _
  have hs : r^2 ≤ n := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have hpow := primePower_dvd_sub_one_of_witness n r 2 j a fuel hn hr (by decide)
    hrd hd hb hfull hshort
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hpow
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (hle.trans (Nat.sub_le _ _)) 2).trans hs)) hmag

theorem reflectedPrimePair
    (p : Nat) (hp : p.Prime) (hq : (2*p-1).Prime) (hpLarge : 1000 < p) :
    intervalExcluded (2*p) (173*((2*p-1)/64)) := by
  let q := 2*p-1
  have hq' : q.Prime := hq
  have hp' (r : Nat) (hd : r ∣ p) (h1 : 1 < r) (h2 : r < p) : False := by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hq'' (r : Nat) (hd : r ∣ q) (h1 : 1 < r) (h2 : r < q) : False := by
    rcases (Nat.dvd_prime hq').mp hd with h | h <;> omega
  have he : q+1 = 2*p := by dsimp [q]; omega
  have h := interval_adjacent_prime_multiples q p q (173*(q/64)) 2 60 2 5
    hq'.one_lt hp.one_lt hq'' hp' (dvd_refl _) (by rw [he]; exact Nat.dvd_mul_left _ _)
    (by dsimp [q]; omega) (by dsimp [q]; omega)
    (by decide) (by decide)
    (by have : 3 < q := by dsimp [q]; omega
        exact this)
    (by have : 137 < p := by omega
        exact this)
    (by dsimp [q]; omega) (le_refl _)
  simpa only [he] using h

#print axioms prime_of_two_power_modular_checks
#print axioms reflectedPrimePair
end Erdos287
