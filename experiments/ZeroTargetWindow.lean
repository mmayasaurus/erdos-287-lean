module
public import RequestBitset
public import CofactorCoverage
public import CompactPrime
public import BridgeCore
public import HarmonicWide
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

/-- A bitset checks one particular forbidden cofactor even when other nonempty
zero-sum row subsets exist. Combined with the harmonic cutoff and a neighboring
prime, it certifies an entire maximum denominator window. -/
theorem bitset_zero_window (p e k K A U : Nat)
    (hp : IsPrimeNat p) (hq : IsPrimeNat (k*p^(e+1)+1))
    (hweights : ∀ c ∈ List.range' 1 K, c ∣ A)
    (hnd : (List.range' 1 K).Nodup)
    (hforbid : (requestBits p A [k] (List.range' 1 K)).testBit 0 = false)
    (hcap : U < (K+1)*p^(e+1))
    (hqcap : U < 2*(k*p^(e+1)+1))
    (hb : 0 < (k*p^(e+1))/500)
    (hu : U ≤ 1358*((k*p^(e+1))/500)) :
    intervalExcluded (k*p^(e+1)+1) U := by
  let H := p^(e+1)
  let N := k*H
  let q := N+1
  intro xs M hx hm hmax hlo hhi
  rcases hx with ⟨_,hpos',hg,he⟩
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => by have := hpos' d hd; omega
  have hmax' : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hmax d hd) hhi
  have hp0 : 0 < p := Nat.lt_trans (by decide : 0 < 1) hp.1
  have hN : N ∉ xs := by
    have h := absent_of_initial_cofactor_residue p e A k K xs hp.1 hp.2 hg hpos he
      (fun d hd => Nat.lt_of_le_of_lt (hmax' d hd) hcap) hweights (by
        intro ks hm hd hkept
        apply forbidden_request_bits p A hp0 [k] (List.range' 1 K) hnd hforbid ks hm hd
        intro r hr _
        have e : r = k := by simpa using hr
        simpa [e] using hkept)
    simpa [N,H,Nat.mul_comm] using h
  have hq' : q ∉ xs := by
    intro hd
    have hh := absent_of_bounded_multiples q 0 1 1 xs hq.1 hq.2
      (smallGaps_nodup xs hg) hpos he
      (by intro d hm; have h := hmax' d hm; simp only [Nat.zero_add,Nat.pow_one]; exact Nat.lt_of_le_of_lt h hqcap)
      (by decide +kernel) (by simp [List.range']; exact hq.1)
    exact hh q hd (by simp)
  obtain ⟨d,hd,hle⟩ := harmonic_low_member_wide N U xs (smallGaps_nodup xs hg) hb hu hmax' hpos he
  have hleft : d < N := Nat.lt_of_le_of_ne hle (fun e => hN (e ▸ hd))
  have hright : N+1 < M := Nat.lt_of_le_of_ne hlo (fun e => hq' (by change N+1 ∈ xs; rw [e]; exact hm))
  exact no_internal_two_omissions xs N hg ⟨d,hd,hleft⟩ ⟨M,hm,hright⟩ hN hq'

#print axioms bitset_zero_window
end Erdos287
