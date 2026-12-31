import CompactDemandGridWrap
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem signed_first_factor_fiber_card (A:Finset ℕ) (a b N:ℤ) (ha:0 < a) (hN:N≠0)
    (h:∀ i∈A,∃ c:ℤ,(a*i-b)*c=N):
    A.card≤2*N.natAbs.divisors.card := by
  classical
  let f:ℕ→ℕ×Bool:=fun i=>((a*i-b).natAbs,decide (0≤a*i-b))
  have hmap:Set.MapsTo f (↑A:Set ℕ) (↑(N.natAbs.divisors ×ˢ (Finset.univ:Finset Bool)):Set (ℕ×Bool)):=by
    intro i hi
    obtain ⟨c,hc⟩:=h i hi
    apply Finset.mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_,by omega⟩,Finset.mem_univ _⟩
    refine ⟨c.natAbs,?_⟩
    change N.natAbs=(a*i-b).natAbs*c.natAbs
    rw [←Int.natAbs_mul,hc]
  have hinj:Set.InjOn f (↑A:Set ℕ):=by
    intro i hi j hj he
    have habs:=congrArg Prod.fst he
    have hs:=congrArg Prod.snd he
    change (a*i-b).natAbs=(a*j-b).natAbs at habs
    change decide (0≤a*i-b)=decide (0≤a*j-b) at hs
    have hsame:(0≤a*i-b)↔(0≤a*j-b):=by
      by_cases h1:0≤a*i-b <;> by_cases h2:0≤a*j-b <;> simp_all
    have heq:a*i-b=a*j-b:=by omega
    have hm:a*(i:ℤ)=a*(j:ℤ):=by omega
    exact_mod_cast (mul_left_cancel₀ ha.ne' hm)
  have hc:=Finset.card_le_card_of_injOn f hmap hinj
  simpa [Finset.card_product,Nat.mul_comm] using hc

theorem inverse_grid_wrap_budget (p K E t:ℕ) [Fact p.Prime] (A:Finset ℕ)
    (hE:0 < E) (hEb:E≤K) (hp:K < p) (ht:0 < t) (htb:t≤4*E)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ i≤K ∧ 0 < j ∧ j≤K ∧
      (i:ZMod p)⁻¹-(j:ZMod p)⁻¹=(t:ZMod p)*(E:ZMod p)⁻¹):
    A.card≤∑ m∈Finset.Icc (-(5*E*K^2/p:ℕ):ℤ) (5*E*K^2/p:ℕ),
      2*(-(E:ℤ)^2-(t:ℤ)*p*m).natAbs.divisors.card := by
  classical
  let M:=5*E*K^2/p
  let T:=Finset.Icc (-(M:ℤ)) (M:ℤ)
  let N:ℤ→ℤ:=fun m=>-(E:ℤ)^2-(t:ℤ)*p*m
  let F:ℤ→Finset ℕ:=fun m=>A.filter (fun i=>N m≠0 ∧ ∃ c:ℤ,((t:ℤ)*i-E)*c=N m)
  have hsub:A⊆T.biUnion F:=by
    intro i hi
    obtain ⟨j,hi0,hib,hj0,hjb,he⟩:=h i hi
    obtain ⟨m,hm,hf,hnz⟩:=inverse_grid_wrap_factor p K E i j t hE hi0 hj0 hEb hib hjb hp ht htb he
    apply Finset.mem_biUnion.mpr
    refine ⟨m,Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_filter.mpr ⟨hi,hnz,((t:ℤ)*j+E),hf⟩⟩ <;> change m.natAbs≤M at hm <;> omega
  calc
    _≤(T.biUnion F).card:=Finset.card_le_card hsub
    _≤∑ m∈T,(F m).card:=Finset.card_biUnion_le
    _≤∑ m∈T,2*(N m).natAbs.divisors.card:=by
      apply Finset.sum_le_sum
      intro m hm
      by_cases hN:N m=0
      · simp [F,hN]
      · apply signed_first_factor_fiber_card (F m) (t:ℤ) E (N m) (by exact_mod_cast ht) hN
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2

#print axioms signed_first_factor_fiber_card
#print axioms inverse_grid_wrap_budget
end Erdos287
