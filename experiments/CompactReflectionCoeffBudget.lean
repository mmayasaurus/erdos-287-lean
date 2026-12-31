import CompactReflectionCoeffFactor
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem signed_factor_fiber_nonzero (A:Finset ℕ) (a b N:ℤ) (ha:a≠0) (hN:N≠0)
    (h:∀ i∈A,∃ j:ℕ,(a*i-b)*(a*j-b)=N):
    A.card≤2*N.natAbs.divisors.card := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · apply signed_factor_fiber_card A (-a) (-b) N (by omega) hN
    intro i hi
    obtain ⟨j,hj⟩:=h i hi
    exact ⟨j,by nlinarith only [hj]⟩
  · exact signed_factor_fiber_card A a b N hp hN h

theorem inverse_coeff_budget (p K B W:ℕ) [Fact p.Prime] (A:Finset ℕ)
    (hp:K < p) (c:ZMod p) (hc:c≠0)
    (hB:0 < B) (hBp:B < p) (hW:0 < W) (hcover:p≤B*W)
    (h:∀ i∈A,∃ j:ℕ,0 < i ∧ i≤K ∧ 0 < j ∧ j≤K ∧
      (i:ZMod p)⁻¹+(j:ZMod p)⁻¹=c):
    ∃ a:ℤ, ∃ b:ℕ, a≠0 ∧ a.natAbs < W ∧ 0 < b ∧ b≤B ∧
      (a:ZMod p)=(b:ZMod p)*c ∧
      A.card≤∑ t∈Finset.Icc (-((W*K^2+2*B*K)/p:ℕ):ℤ) (((W*K^2+2*B*K)/p:ℕ):ℤ),
        2*((b:ℤ)^2+a*p*t).natAbs.divisors.card := by
  classical
  obtain ⟨a,b,ha,haW,hb,hbB,hcast⟩:=zmod_small_coefficients p B W c hc hB hBp hW hcover
  refine ⟨a,b,ha,haW,hb,hbB,hcast,?_⟩
  let M:ℕ:=(W*K^2+2*B*K)/p
  let T:=Finset.Icc (-(M:ℤ)) (M:ℤ)
  let N:ℤ→ℤ:=fun t=>(b:ℤ)^2+a*p*t
  let F:ℤ→Finset ℕ:=fun t=>A.filter (fun i=>N t≠0 ∧ ∃ j:ℕ,(a*i-b)*(a*j-b)=N t)
  have hsub:A⊆T.biUnion F:=by
    intro i hi
    obtain ⟨j,hi0,hib,hj0,hjb,he⟩:=h i hi
    obtain ⟨t,ht,hf,hnz⟩:=inverse_pair_coeff_wrap p K i j B W hi0 hj0 hib hjb hp c a b haW.le hb hbB (hbB.trans_lt hBp) hcast he
    change t.natAbs≤M at ht
    apply Finset.mem_biUnion.mpr
    refine ⟨t,Finset.mem_Icc.mpr ⟨?_,?_⟩,Finset.mem_filter.mpr ⟨hi,hnz,j,hf⟩⟩ <;> omega
  calc
    _≤(T.biUnion F).card:=Finset.card_le_card hsub
    _≤∑ t∈T,(F t).card:=Finset.card_biUnion_le
    _≤∑ t∈T,2*(N t).natAbs.divisors.card:=by
      apply Finset.sum_le_sum
      intro t ht
      by_cases hN:N t=0
      · simp [F,hN]
      · apply signed_factor_fiber_nonzero (F t) a b (N t) ha hN
        intro i hi
        exact (Finset.mem_filter.mp hi).2.2

#print axioms signed_factor_fiber_nonzero
#print axioms inverse_coeff_budget
end Erdos287
