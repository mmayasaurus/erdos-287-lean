import PrimeDyadicLowerCount
open Filter
open scoped Topology
namespace Erdos287

def halfPrimePool (H:ℕ) : Finset ℕ := (Nat.primesLE H)\Nat.primesLE (H/2)

theorem halfPrimePool_card (H:ℕ) :
    (halfPrimePool H).card=Nat.primeCounting H-Nat.primeCounting (H/2) := by
  unfold halfPrimePool
  have hsub:Nat.primesLE (H/2)⊆Nat.primesLE H:=by
    intro p hp
    have h:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.1.trans (Nat.div_le_self _ _),h.2⟩
  rw [Finset.card_sdiff_of_subset hsub,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]

theorem halfPrimePool_prime (H:ℕ):∀ q∈halfPrimePool H,q.Prime:=by
  intro q hq
  exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hq).1).2

theorem halfPrimePool_subset (a H:ℕ) (ha:2*a≤H+1) : halfPrimePool H⊆Finset.Icc a H := by
  intro q hq
  obtain ⟨hu,hv⟩:=Finset.mem_sdiff.mp hq
  have h:=Nat.mem_primesLE.mp hu
  have hl: H/2<q:=by
    by_contra! hle
    exact hv (Nat.mem_primesLE.mpr ⟨hle,h.2⟩)
  exact Finset.mem_Icc.mpr ⟨by omega,h.1⟩

theorem eventually_halfPrimePool_large:
    ∀ᶠ H:ℕ in atTop, (H:ℝ)^(1/2:ℝ)≤((halfPrimePool H).card:ℝ):=by
  filter_upwards [eventually_prime_half_interval_count] with H h
  rw [halfPrimePool_card,Nat.cast_sub]
  · exact h
  · exact Nat.monotone_primeCounting (Nat.div_le_self _ _)
#print axioms halfPrimePool_card
#print axioms eventually_halfPrimePool_large
end Erdos287
