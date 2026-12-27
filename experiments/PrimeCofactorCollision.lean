import PrimeCofactorInjectivity
open scoped BigOperators
namespace Erdos287

theorem prime_cofactor_collision (Q:Finset ℕ) (p k:ℕ)
    (hp:0<p) (hQ:∀ q∈Q,q.Prime) (hc:p<Q.card.choose k):
    ∃ A B:Finset ℕ,A⊆Q ∧ B⊆Q ∧ A.card=k ∧ B.card=k ∧
       (∑ q∈A,(q:ZMod p)⁻¹)=(∑ q∈B,(q:ZMod p)⁻¹) ∧
       (∑ q∈A,(1:ℚ)/q)≠∑ q∈B,(1:ℚ)/q := by
  classical
  letI:NeZero p:=⟨hp.ne'⟩
  let P:=Q.powersetCard k
  let f:=fun A:Finset ℕ=>∑ q∈A,(q:ZMod p)⁻¹
  have hcard:P.card>Fintype.card (ZMod p):=by
    rw [ZMod.card]
    simpa [P,Finset.card_powersetCard] using hc
  have hn:¬Set.InjOn f ↑P:=by
    intro hinj
    have h1:=Finset.card_image_of_injOn hinj
    have h2:=Finset.card_le_univ (P.image f)
    omega
  unfold Set.InjOn at hn
  push_neg at hn
  obtain ⟨A,hA,B,hB,hAB,hne⟩:=hn
  have hA':A⊆Q ∧ A.card=k:=Finset.mem_powersetCard.mp hA
  have hB':B⊆Q ∧ B.card=k:=Finset.mem_powersetCard.mp hB
  refine ⟨A,B,hA'.1,hB'.1,hA'.2,hB'.2,hAB,?_⟩
  intro h
  exact hne (prime_subset_mass_injective Q A B hQ hA'.1 hB'.1 h)

#print axioms prime_cofactor_collision
end Erdos287
