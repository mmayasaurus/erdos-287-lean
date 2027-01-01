import CompactParityStartPack
import CompactPrimeGapDebtTradeoff
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- Finite transfer for almost-all short intervals, with no
requirement that the good starts occupy a fixed sparse grid.
The prime-existence hypothesis can be supplied by Jia's theorem
at the original and half scales, with a shifted second interval. -/
theorem dense_start_prime_debt (S : Finset ℕ) (a M h : ℕ)
    (G : Finset ℕ) (p q : ℕ → ℕ) (hh:0<h) (hM:100≤M)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hgood:∀ n∈G,(p n).Prime ∧ (q n).Prime ∧
      M<2*p n ∧ M<3*q n ∧ a≤p n ∧ 2*q n≤M ∧
      n≤p n ∧ p n<2*q n ∧ 2*q n≤n+h ∧ (2*q n-p n)%2=1) :
    ∃ k:ℕ, G.card≤h*(k+(unitDefectSites S a M).card) ∧
      (M/3)^k≤(gridMass S).den := by
  obtain ⟨P,hP,hcard,hspacing⟩:=spaced_start_pack G h hh
  have hprime:∀ n∈P,(p n).Prime∧(q n).Prime:=fun n hn=>
    ⟨(hgood n (hP hn)).1,(hgood n (hP hn)).2.1⟩
  have hband:∀ n∈P,3<p n∧3<q n∧M<2*p n∧M<3*q n∧
      a≤p n∧p n≤2*q n∧2*q n≤M∧(2*q n-p n)%2=1:=by
    intro n hn
    obtain ⟨hp,hq,hpM,hqM,ha,hqB,hnp,hpq,hqn,hpar⟩:=hgood n (hP hn)
    exact ⟨by omega,by omega,hpM,hqM,ha,hpq.le,hqB,hpar⟩
  have hdis:∀ i∈P,∀ j∈P,i≠j→2*q i≤p j∨2*q j≤p i:=by
    intro i hi j hj hn
    obtain ⟨_,_,_,_,_,_,hip,_,hiq,_⟩:=hgood i (hP hi)
    obtain ⟨_,_,_,_,_,_,hjp,_,hjq,_⟩:=hgood j (hP hj)
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact Or.inl (by have := hspacing i hi j hj hl;omega)
    · exact Or.inr (by have := hspacing j hj i hi hl;omega)
  have hsep:∀ i∈P,∀ j∈P,i≠j→p i≠p j∧p i≠q j∧q i≠p j∧q i≠q j:=by
    intro i hi j hj hn
    obtain ⟨_,_,hpM,_,_,hqB,_,hip,_,_⟩:=hgood i (hP hi)
    obtain ⟨_,_,hpM',_,_,hqB',_,hjp,_,_⟩:=hgood j (hP hj)
    rcases hdis i hi j hj hn with hd|hd <;> omega
  obtain ⟨C,hC,hcount,hden⟩:=prime_gap_debt_tradeoff S a M P p q hprime hsep hdis hband hS hg
  refine ⟨C.card,hcard.trans (Nat.mul_le_mul_left h hcount),?_⟩
  have hmin:∀ i∈C,M/3≤min (p i) (q i):=by
    intro i hi
    obtain ⟨_,_,hpM,hqM,_⟩:=hgood i (hP (hC hi))
    omega
  have hprod:(M/3)^C.card≤∏ i∈C,min (p i) (q i):=by
    simpa using Finset.prod_le_prod hmin
  exact hprod.trans hden

#print axioms dense_start_prime_debt
end Erdos287.CompactPole
