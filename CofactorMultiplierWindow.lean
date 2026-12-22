module

public import CofactorKernelChecker
public import DyadicFlexibleCascade
public import BridgeCore

@[expose] public section


namespace Erdos287
/-- A split certificate can replace the positive-weight budget at a
prime-power multiple H*k lying immediately below a prime. -/
theorem multiplier_window (q t k p A K U : Nat) (left right : List Nat)
    (hq : 1 < q) (hp : 3 < p)
    (primeQ : ∀ r, r ∣ q → 1 < r → r < q → False)
    (primeP : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hpair : p = q^(t+1)*k+1)
    (hcover : left++right = List.range' 1 K)
    (hweight : ∀ z ∈ List.range' 1 K, z ∣ A)
    (hcheck : cofactorSplitCheck q A left right = true)
    (hqcap : U < (K+1)*q^(t+1))
    (hpcap : U < 3*p)
    (hB : 0 < (p-1)/64) (hcap : U ≤ 173*((p-1)/64)) :
    intervalExcluded p U := by
  intro xs M hc hm hu hlo hhi
  obtain ⟨_,hp',hg,he⟩ := hc
  have hpos : ∀ d ∈ xs, 0 < d := fun d hd => by have := hp' d hd; omega
  have hb : ∀ d ∈ xs, d ≤ U := fun d hd => Nat.le_trans (hu d hd) hhi
  have hqabs := absent_of_initial_cofactor_residue q t A k K xs hq primeQ hg hpos he
    (fun d hd => Nat.lt_of_le_of_lt (hb d hd) hqcap) hweight (by
      rw [← hcover]
      exact cofactorSplitCheck_sound q A k left right (by omega) hcheck)
  have hpabs := absent_of_bounded_multiples p 0 2 2 xs (by omega) primeP
    (smallGaps_nodup _ hg) hpos he
    (by simpa using fun d hd => Nat.lt_of_le_of_lt (hb d hd) hpcap)
    (by decide) (by change 3 < p; exact hp)
  have hN : p-1 = q^(t+1)*k := by omega
  have hpn : p-1+1 = p := by omega
  apply internal_pair_of_harmonic_cap xs M U (p-1) hg hpos he hm hb
    (by omega) hcap hB
  · simpa only [hN] using hqabs
  · rw [hpn]
    intro hmem
    apply hpabs p hmem
    simp

#print axioms multiplier_window
end Erdos287
