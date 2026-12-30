import CompactUniformGrowingAllCofactor
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem deep_base_card_bound (p:ℕ) (hp:p.Prime):
    max 1 (deepBase p).card≤max p 8 := by
  by_cases hh:p=2
  · subst p
    decide +kernel
  · have h3:3≤p:=by have :=hp.two_le;omega
    have hsub:deepBase p⊆Finset.Icc 1 (max p 8):=by
      intro k hk
      obtain ⟨_,h0,hu,_⟩:=deepBase_props p hp h3 k hk
      exact Finset.mem_Icc.mpr ⟨h0,hu⟩
    have hc:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega

theorem full_prime_pool_card_bound (I:Finset ℕ) (H:ℕ) (hI:∀p∈I,p.Prime∧p≤H):
    (∑ p∈I,max 1 (deepBase p).card)≤(H+1)*(H+8) := by
  have hcard:I.card≤H+1:=by
    have hs:I⊆Finset.range (H+1):=fun p hp=>Finset.mem_range.mpr (by have :=(hI p hp).2;omega)
    simpa using Finset.card_le_card hs
  calc
    _≤∑ p∈I,(H+8):=Finset.sum_le_sum (fun p hp=>(deep_base_card_bound p (hI p hp).1).trans (by have :=(hI p hp).2;omega))
    _=I.card*(H+8):=by simp
    _≤(H+1)*(H+8):=Nat.mul_le_mul_right _ hcard
#print axioms full_prime_pool_card_bound
end Erdos287.FreeLayerLift
