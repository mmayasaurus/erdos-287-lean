import CompactDescendingTop
open scoped BigOperators
namespace Erdos287.FreeLayerLift
structure LowerMenuFamily where
  primes : Finset ℕ
  cap : ℕ
  prime : ∀ p∈primes,p.Prime
  min_prime : ∀ p∈primes,7≤p
  bandK : ℕ → ℕ → Finset ℕ
  bandK_props : ∀ p r:ℕ,p∈primes→0<r→
    (bandK p r).card≤cap ∧ ∀ k∈bandK p r,Even k ∧ 21*p^r≤100*k ∧ 100*k≤94*p^r ∧
      ∀ q:ℕ,q.Prime→p≤q→¬q∣k
  bandK_cover : ∀ p r:ℕ,p∈primes→0<r→∀ x:ZMod p,
    ∃ T⊆bandK p r,(∑ k∈T,(k:ZMod p)⁻¹)=x
end Erdos287.FreeLayerLift
