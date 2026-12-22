module

public import FreshBridge
public import CoverLCM

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem adjacent_family_window (p q b k l U : Nat)
    (hp : p.Prime) (hq : q.Prime)
    (hpair : (b+1)*p = b*q+1)
    (hkp : U < (k+1)*q) (hlp : U < (l+1)*p)
    (hk : ((List.range' 1 k).map (fun c => listLCM (List.range' 1 k)/c)).sum < q)
    (hl : ((List.range' 1 l).map (fun c => listLCM (List.range' 1 l)/c)).sum < p)
    (hblock : 0 < (b*q)/64) (hu : U ≤ 173*((b*q)/64)) :
    intervalExcluded (b*q+1) U := by
  have hpd (r : Nat) (hd : r ∣ p) (h1 : 1 < r) (h2 : r < p) : False := by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hqd (r : Nat) (hd : r ∣ q) (h1 : 1 < r) (h2 : r < q) : False := by
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  exact interval_adjacent_prime_multiples q p (b*q) U
    (listLCM (List.range' 1 k)) (listLCM (List.range' 1 l)) k l
    hq.one_lt hp.one_lt hqd hpd (Nat.dvd_mul_left _ _)
    (by rw [← hpair]; exact Nat.dvd_mul_left _ _)
    hkp hlp (lcm_cofactors k) (lcm_cofactors l) hk hl hblock hu
#print axioms adjacent_family_window
end Erdos287
