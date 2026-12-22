module

public import FreshBridge

@[expose] public section

namespace Erdos287
theorem forwardPrimePair
    (p : Nat) (hp : p.Prime) (hq : (2*p+1).Prime) (hpLarge : 1000 < p) :
    intervalExcluded (2*p+1) (173*((2*p)/64)) := by
  let q := 2*p+1
  have hq' : q.Prime := hq
  have hp' (r : Nat) (hd : r ∣ p) (h1 : 1 < r) (h2 : r < p) : False := by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hq'' (r : Nat) (hd : r ∣ q) (h1 : 1 < r) (h2 : r < q) : False := by
    rcases (Nat.dvd_prime hq').mp hd with h | h <;> omega
  exact interval_adjacent_prime_multiples p q (2*p) (173*((2*p)/64)) 60 2 5 2
    hp.one_lt hq'.one_lt hp' hq'' (Nat.dvd_mul_left _ _) (dvd_refl _)
    (by omega) (by dsimp [q]; omega) (by decide) (by decide)
    (by have : 137 < p := by omega
        exact this)
    (by have : 3 < q := by dsimp [q]; omega
        exact this)
    (by omega) (le_refl _)
#print axioms forwardPrimePair
end Erdos287
