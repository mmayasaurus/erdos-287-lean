module

public import PowerFamily
public import HarmonicWide

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem power_family_window_wide (q t k K U : Nat)
    (hq : q.Prime) (hp : (k*q^(t+1)+1).Prime)
    (hQ : U < (K+1)*q^(t+1))
    (hP : U < 3*(k*q^(t+1)+1))
    (hbudget : ((List.range' 1 K).map (fun c => listLCM (List.range' 1 K)/c)).sum < q)
    (hp3 : 3 < k*q^(t+1)+1)
    (hblock : 0 < (k*q^(t+1))/500)
    (hu : U ≤ 1358*((k*q^(t+1))/500)) :
    intervalExcluded (k*q^(t+1)+1) U := by
  let N := k*q^(t+1)
  let p := N+1
  have hqdiv (r : Nat) (hd : r ∣ q) (h1 : 1 < r) (h2 : r < q) : False := by
    rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega
  have hpdiv (r : Nat) (hd : r ∣ p) (h1 : 1 < r) (h2 : r < p) : False := by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨_, hpos', hg, he⟩
  have hn := smallGaps_nodup xs hg
  have hpos : ∀ d ∈ xs, 0<d := fun d hd => by have := hpos' d hd; omega
  have hmax' : ∀ d ∈ xs, d ≤ U := fun d hd => le_trans (hmax d hd) hhi
  have h0 := absent_of_bounded_multiples q t (listLCM (List.range' 1 K)) K xs
    hq.one_lt hqdiv hn hpos he (fun d hd => lt_of_le_of_lt (hmax' d hd) hQ)
    (lcm_cofactors K) hbudget
  have h1 := absent_of_bounded_multiples p 0 2 2 xs hp.one_lt hpdiv hn hpos he
    (by simpa [p,N] using fun d hd => lt_of_le_of_lt (hmax' d hd) hP)
    (by simp [List.range']) (by change 3 < p; omega)
  have hx0 : N ∉ xs := fun hd => h0 _ hd (by dsimp [N]; exact Nat.dvd_mul_left _ _)
  have hx1 : N+1 ∉ xs := fun hd => h1 _ hd (by simpa [p] using dvd_refl p)
  obtain ⟨d,hd,hle⟩ := harmonic_low_member_wide N U xs hn hblock hu hmax' hpos he
  have hdlt : d<N := lt_of_le_of_ne hle (fun e => hx0 (e ▸ hd))
  have hmgt : N+1<M := lt_of_le_of_ne hlo (fun e => hx1 (e.symm ▸ hm))
  exact no_internal_two_omissions xs N hg ⟨d,hd,hdlt⟩ ⟨M,hm,hmgt⟩ hx0 hx1

#print axioms power_family_window_wide
end Erdos287
