import CompactPrimeGapDebtTradeoff
namespace Erdos287.CompactPole
open scoped BigOperators
set_option maxHeartbeats 0

/-- If at most k unit defects occur, at least R-k pair debts must
survive in the reduced denominator. For each fixed R this is
unconditional at sufficiently large scales, by ordinary PNT. -/
theorem eventually_gap_debt_tradeoff (R:ℕ):
    ∃ B:ℕ,∀ M:ℕ,B≤M→∀ S:Finset ℕ,∀ a:ℕ,
      0<a→2*a≤M→S⊆Finset.Icc a M→compactGapSafe S a M→
      (M/3)^(R-(unitDefectSites S a M).card)≤(gridMass S).den := by
  classical
  obtain ⟨B,hB⟩:=Erdos287.eventually_prime_pairs_in_band R
  refine ⟨max B 100,?_⟩
  intro M hM S a ha ham hS hg
  have hM100:100≤M:=(le_max_right _ _).trans hM
  obtain ⟨P,Q,hPQ,hsep⟩:=hB M ((le_max_left _ _).trans hM)
  have hprime:∀ j∈(Finset.univ:Finset (Fin R)),(P j).Prime∧(Q j).Prime:=by
    intro j hj
    exact ⟨(hPQ j).1,(hPQ j).2.1⟩
  have hPbig:∀ j,2*P j>M:=fun j=>(hPQ j).2.2.2.2.1
  have hQsmall:∀ j,2*Q j<M:=by
    intro j
    have h:10*(2*Q j)<8*M:=(hPQ j).2.2.2.2.2.2.2.1
    omega
  have hPQsep:∀ i j:Fin R,i≠j→P i≠P j∧P i≠Q j∧Q i≠P j∧Q i≠Q j:=by
    intro i j hn
    have hpq:∀ k:Fin R,P k<2*Q k:=(fun k=>(hPQ k).2.2.2.2.2.2.1)
    have h1:=hPbig i
    have h2:=hPbig j
    have h3:=hQsmall i
    have h4:=hQsmall j
    rcases lt_or_gt_of_ne hn with h|h
    · have hh:=hsep i j h
      have hi:=hpq i
      have hj:=hpq j
      exact ⟨by omega,by omega,by omega,by omega⟩
    · have hh:=hsep j i h
      have hi:=hpq i
      have hj:=hpq j
      exact ⟨by omega,by omega,by omega,by omega⟩
  have hdis:∀ i∈(Finset.univ:Finset (Fin R)),∀ j∈(Finset.univ:Finset (Fin R)),i≠j→
      2*Q i≤P j∨2*Q j≤P i:=by
    intro i hi j hj hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact Or.inl (hsep i j h).le
    · exact Or.inr (hsep j i h).le
  have hband:∀ i∈(Finset.univ:Finset (Fin R)),3<P i∧3<Q i∧M<2*P i∧M<3*Q i∧
      a≤P i∧P i≤2*Q i∧2*Q i≤M∧(2*Q i-P i)%2=1:=by
    intro i hi
    obtain ⟨hp,hq,hq3,hqM,hpM,h7,hPQ,h8,hpar⟩:=hPQ i
    exact ⟨by omega,hq3,hpM,hqM,by omega,hPQ.le,by omega,hpar⟩
  obtain ⟨C,hC,hc,hd⟩:=prime_gap_debt_tradeoff S a M Finset.univ P Q hprime
    (fun i hi j hj hn=>hPQsep i j hn) hdis hband
    (fun d hd=>by have hh:=Finset.mem_Icc.mp (hS hd);omega) hg
  have hmin:∀ i∈C,M/3≤min (P i) (Q i):=by
    intro i hi
    obtain ⟨hp,hq,hq3,hqM,hpM,h7,hPQ,h8,hpar⟩:=hPQ i
    omega
  have hprod:(M/3)^C.card≤∏ i∈C,min (P i) (Q i):=by
    simpa using Finset.prod_le_prod hmin
  have hc':R-(unitDefectSites S a M).card≤C.card:=by
    simpa only [Finset.card_univ,Fintype.card_fin] using (show
      (Finset.univ:Finset (Fin R)).card-(unitDefectSites S a M).card≤C.card by omega)
  exact (Nat.pow_le_pow_right (by omega) hc').trans (hprod.trans hd)

#print axioms eventually_gap_debt_tradeoff
end Erdos287.CompactPole
