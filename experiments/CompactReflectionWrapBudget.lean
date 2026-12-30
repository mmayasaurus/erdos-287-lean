import CompactReflectionSignedDivisor
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- No cubic cutoff: every possible wrap contributes one signed-factor fiber. -/
theorem inverse_wrap_budget (p K l n:ℕ) [Fact p.Prime] (A:Finset ℕ)
    (hl:0 < l) (hn:0 < n) (hlb:l≤K) (hnb:n≤K) (hp:K < p)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ i≤K ∧ 0 < j ∧ j≤K ∧
      (i:ZMod p)⁻¹+(j:ZMod p)⁻¹=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    A.card≤∑ t∈Finset.Icc (-(2*K^3/p:ℕ):ℤ) (2*K^3/p:ℕ),
      2*(((l*n:ℕ):ℤ)^2+((l+n:ℕ):ℤ)*p*t).natAbs.divisors.card := by
  classical
  let M:=2*K^3/p
  let a:ℤ:=(l+n:ℕ)
  let b:ℤ:=(l*n:ℕ)
  let T:=Finset.Icc (-(M:ℤ)) (M:ℤ)
  let N:ℤ→ℤ:=fun t=>b^2+a*p*t
  let F:ℤ→Finset ℕ:=fun t=>A.filter (fun i=>N t≠0 ∧ ∃ j:ℕ,(a*i-b)*(a*j-b)=N t)
  have hsub:A⊆T.biUnion F:=by
    intro i hi
    obtain ⟨j,hi0,hib,hj0,hjb,he⟩:=h i hi
    obtain ⟨t,ht,_,hf,hnz⟩:=inverse_pair_wrap p K i j l n hi0 hj0 hl hn hib hjb hlb hnb hp he
    apply Finset.mem_biUnion.mpr
    refine ⟨t,Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_filter.mpr ⟨hi,hnz,j,hf⟩⟩ <;> change t.natAbs≤M at ht <;> omega
  calc
    _≤(T.biUnion F).card:=Finset.card_le_card hsub
    _≤∑ t∈T,(F t).card:=Finset.card_biUnion_le
    _≤∑ t∈T,2*(N t).natAbs.divisors.card:=by
      apply Finset.sum_le_sum
      intro t ht
      by_cases hN:N t=0
      · simp [F,hN]
      · apply signed_factor_fiber_card (F t) a b (N t) (by dsimp [a]; positivity) hN
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2

#print axioms inverse_wrap_budget
end Erdos287
