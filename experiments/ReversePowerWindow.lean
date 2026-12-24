module
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

/-- General window from a smaller prime power and a single
large prime. Only the exact cofactor sums need to be checked. -/
theorem prime_power_adjacent_window_both (p t q u n U k l : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpn : p^(t+1)∣n) (hqn : q^(u+1)∣n+1)
    (hk : U<(k+1)*p^(t+1)) (hl : U<(l+1)*q^(u+1))
    (ha : ((List.range' 1 k).map (fun c=>listLCM (List.range' 1 k)/c)).sum<p)
    (hb : ((List.range' 1 l).map (fun c=>listLCM (List.range' 1 l)/c)).sum<q)
    (hblock : 0<n/5000) (hu : U≤13590*(n/5000)) :
    intervalExcluded (n+1) U := by
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨_, hpos', hg, he⟩
  have hn := smallGaps_nodup xs hg
  have hpos : ∀ d∈xs,0<d := fun d hd=>by have := hpos' d hd; omega
  have hmax' : ∀ d∈xs,d≤U := fun d hd=>(hmax d hd).trans hhi
  have pp : ∀ r,r ∣ p → 1 < r → r < p → False := by
    intro r hr h1 h2
    rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega
  have pq : ∀ r,r ∣ q → 1 < r → r < q → False := by
    intro r hr h1 h2
    rcases (Nat.dvd_prime hq).mp hr with h|h <;> omega
  have hP := absent_of_bounded_multiples p t (listLCM (List.range' 1 k)) k xs
    hp.one_lt pp hn hpos he (fun d hd=>(hmax' d hd).trans_lt hk) (lcm_cofactors k) ha
  have hQ := absent_of_bounded_multiples q u (listLCM (List.range' 1 l)) l xs
    hq.one_lt pq hn hpos he (fun d hd=>(hmax' d hd).trans_lt hl) (lcm_cofactors l) hb
  have h0 : n∉xs := fun hd=>hP _ hd hpn
  have h1 : n+1∉xs := fun hd=>hQ _ hd hqn
  obtain ⟨d,hd,hnd⟩ := harmonic_low_member_oma_tight n U xs hn hblock hu hmax' hpos he
  have hleft : d<n := Nat.lt_of_le_of_ne hnd (fun hh=>h0 (hh ▸ hd))
  have hright : n+1<M := Nat.lt_of_le_of_ne hlo (fun hh=>h1 (hh.symm ▸ hm))
  exact no_internal_two_omissions xs n hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ h0 h1

#print axioms prime_power_adjacent_window_both
end Erdos287
