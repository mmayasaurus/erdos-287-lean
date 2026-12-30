import CompactReflectionWrap
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A signed divisor fiber has at most twice the unsigned divisor count. -/
theorem signed_factor_fiber_card (A:Finset ℕ) (a b N:ℤ) (ha:0 < a) (hN:N≠0)
    (h:∀ i∈A,∃ j:ℕ,(a*i-b)*(a*j-b)=N):
    A.card≤2*N.natAbs.divisors.card := by
  classical
  let f:ℕ→ℕ×Bool:=fun i=>((a*i-b).natAbs,decide (0≤a*i-b))
  have hmap:Set.MapsTo f (↑A:Set ℕ) (↑(N.natAbs.divisors ×ˢ (Finset.univ:Finset Bool)):Set (ℕ×Bool)):=by
    intro i hi
    obtain ⟨j,hj⟩:=h i hi
    apply Finset.mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_,by omega⟩,Finset.mem_univ _⟩
    refine ⟨(a*j-b).natAbs,?_⟩
    change N.natAbs=(a*i-b).natAbs*(a*j-b).natAbs
    rw [←Int.natAbs_mul,hj]
  have hinj:Set.InjOn f (↑A:Set ℕ):=by
    intro i hi j hj he
    have habs:=congrArg Prod.fst he
    have hs:=congrArg Prod.snd he
    change (a*i-b).natAbs=(a*j-b).natAbs at habs
    change decide (0≤a*i-b)=decide (0≤a*j-b) at hs
    have hsame:(0≤a*i-b)↔(0≤a*j-b):=by
      by_cases h1:0≤a*i-b <;> by_cases h2:0≤a*j-b <;> simp_all
    have heq:a*i-b=a*j-b:=by
      omega
    have hm:a*(i:ℤ)=a*(j:ℤ):=by omega
    exact_mod_cast (mul_left_cancel₀ ha.ne' hm)
  have hc:=Finset.card_le_card_of_injOn f hmap hinj
  simpa [Finset.card_product,Nat.mul_comm] using hc

#print axioms signed_factor_fiber_card
end Erdos287
