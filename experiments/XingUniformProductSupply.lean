import XingUniformCofactorCount
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- An explicit pair of band inequalities guarantees a uniform cofactor
count for every r-element prime subset. -/
theorem xing_uniform_product_supply (P:Finset ℕ) (r L U q X Z K:ℕ)
    (hq:q.Prime) (hq3:3≤q) (hX:0<X) (hXZ:X≤Z) (hLU:L≤U)
    (hP:∀ p∈P,p.Prime∧Odd p∧p≠q∧L≤p∧p≤U)
    (hL:Z<L^r*L)
    (hwidth:U^r*(2*(K+L.sqrt+2)*60+4)≤Z-X) :
    ∃ S:Finset ℕ,K*P.card.choose r≤S.card ∧
      ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z ∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤U) := by
  classical
  have hex:∀ T:Finset ℕ,∃ C:Finset ℕ,T∈P.powersetCard r→K≤C.card ∧
      ∀ d∈C,0<d∧d<L∧d≤U∧Odd d∧Squarefree d∧¬q∣d∧
        X≤(∏ p∈T,p)*d∧(∏ p∈T,p)*d≤Z := by
    intro T
    by_cases hT:T∈P.powersetCard r
    · obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hT
      have hB:0<∏ p∈T,p:=Finset.prod_pos fun p hp=>(hP p (hsub hp)).1.pos
      have hlo:L^r≤∏ p∈T,p:=by
        rw [←hcard,←Finset.prod_const]
        exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.1
      have hhi:(∏ p∈T,p)≤U^r:=by
        rw [←hcard,←Finset.prod_const]
        exact Finset.prod_le_prod' fun p hp=>(hP p (hsub hp)).2.2.2.2
      obtain ⟨C,hCK,hC⟩:=xing_uniform_cofactor_count X Z (∏ p∈T,p) L K q hB hX hXZ hq hq3
        (hL.trans_le (Nat.mul_le_mul_right L hlo)) ((Nat.mul_le_mul_right _ hhi).trans hwidth)
      refine ⟨C,fun _=>⟨hCK,?_⟩⟩
      intro d hd
      obtain ⟨hd0,hdL,hdo,hds,hdq,hdlo,hdhi⟩:=hC d hd
      exact ⟨hd0,hdL,hdL.le.trans hLU,hdo,hds,hdq,hdlo,hdhi⟩
    · exact ⟨∅,fun h=>False.elim (hT h)⟩
  choose C hC using hex
  obtain ⟨S,hS,hprop⟩:=xing_product_join P r L U q X Z C hq hP (fun T hT=>(hC T hT).2)
  refine ⟨S,?_,hprop⟩
  rw [hS,←Finset.card_powersetCard]
  calc
    K*(P.powersetCard r).card = ∑ T∈P.powersetCard r,K := by simp [mul_comm]
    _≤_:=Finset.sum_le_sum fun T hT=>(hC T hT).1

#print axioms xing_uniform_product_supply
end Erdos287
