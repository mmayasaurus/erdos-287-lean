import CompactSparseCoverage
import CompactExpandedTopMenus
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def initialMenuFamily : TopMenuFamily where
  primes:=Expanded.evenBasePrimes
  menu:=Expanded.topK
  cap:=10
  prime:=Expanded.evenBasePrime
  min_prime:=Expanded.evenBaseMin
  top_props:=Expanded.topK_props
  full:=Expanded.top_cover

theorem sparse_append_exists (F:TopMenuFamily) :
    ∃ G:TopMenuFamily, F.primes⊆G.primes ∧ G.primes.card=F.primes.card+1 := by
  let L:=F.primes.sup id
  obtain ⟨p,hp,hp'⟩:=Nat.exists_infinite_primes ((1000*F.oldProduct)^6+L+13+1)
  -- mathlib's theorem returns p≥threshold and primality
  have hmin:13≤p:=by omega
  have hbig:(1000*F.oldProduct)^6≤p:=by omega
  have hm:100*F.oldProduct≤p:=by
    have hM:=F.oldProduct_pos
    have h:(1000*F.oldProduct)^1≤(1000*F.oldProduct)^6:=Nat.pow_le_pow_right (by positivity) (by decide)
    simp at h
    omega
  have hlarge:∀ q∈F.primes,q<p:=by
    intro q hq
    have hq':q≤L:=Finset.le_sup (f:=id) hq
    omega
  let G:=F.appendPrime p hp' hm hlarge hmin (F.sparse_full p hp' hbig)
  refine ⟨G,?_,F.appendPrime_card p hp' hm hlarge hmin _⟩
  exact Finset.subset_insert p F.primes

theorem sparse_family_exists (n:ℕ):
    ∃ F:TopMenuFamily,initialMenuFamily.primes⊆F.primes ∧
       F.primes.card=initialMenuFamily.primes.card+n := by
  induction n with
  | zero => exact ⟨initialMenuFamily,by rfl,by simp⟩
  | succ n ih =>
    obtain ⟨F,hF,hcard⟩:=ih
    obtain ⟨G,hG,hc⟩:=sparse_append_exists F
    exact ⟨G,hF.trans hG,by omega⟩

theorem arbitrarily_many_cleared_primes (n N:ℕ):
    ∃ F:TopMenuFamily,initialMenuFamily.primes⊆F.primes ∧
       25+n=F.primes.card ∧
      ∃ B>N,∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈F.primes,(p:ℤ)^(Nat.log p B)∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
        |bandMass S-1|≤(1:ℚ)/(N+1) := by
  obtain ⟨F,hF,hcard⟩:=sparse_family_exists n
  have h25: initialMenuFamily.primes.card=25:=by decide +kernel
  exact ⟨F,hF,by omega,F.bounded_arbitrarily_near_one N⟩

#print axioms sparse_append_exists
#print axioms arbitrarily_many_cleared_primes
end Erdos287.FreeLayerLift
