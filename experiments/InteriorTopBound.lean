import GrowingTopPowerCriterion
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- Once the four-base estimate is supplied, interior endpoints
outside the small product pool admit arbitrarily accurate
gap-safe near-solutions passing all logarithmically many watched
prime congruences. Exact equality is not asserted. -/
theorem eventually_interior_top_bound (hbound:∀ B E:ℝ,1≤B→1≤E→topPowerLogBound B E)
    (c:ℝ) (hc:0<c) (hc1:c≤1) :
    ∀ᶠ r:ℕ in atTop,
    ∃ P:Finset ℕ,P.card=r ∧ (∀ p∈P,p.Prime ∧ p≤r^2) ∧
      ∀ a M:ℕ,0<a→2*a<M→2^(4*r)≤M→M<2^(4*(r+1))→
      c*(M:ℝ)≤a→
      1+c≤Real.log (M:ℝ)-Real.log (a:ℝ)→
      Real.log (M:ℝ)-Real.log (a:ℝ)≤2-2*c→
      let B:=4*(r^2+2*r+1)
      let L:=4*(r+1)
      a∉highPowerProductPool P B L → M∉highPowerProductPool P B L →
      ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
        |(∑ d∈S,(1:ℚ)/d)-1|≤((r*Nat.log 2 M+1:ℕ):ℚ)/a ∧
        ((r*Nat.log 2 M+1:ℕ):ℝ)/a<c := by
  filter_upwards [eventually_interior_growing_mass c hc hc1,eventually_growing_top_separated hbound] with r hP hsep
  obtain ⟨P,hPc,hprime,hfinish⟩:=hP
  refine ⟨P,hPc,hprime,?_⟩
  intro a M ha hw hmlo hmhi haC hloglo hloghi B L haE hME
  apply hfinish a M ha hw hmlo hmhi haC hloglo hloghi haE hME
  intro p hp q hq hne i j u v hi hiL hj hjL hu huB hv hvB hscaleP hscaleQ
  exact hsep M hmlo p q i j u v (hprime p hp).1.pos (hprime q hq).1.pos
    (hprime p hp).2 (hprime q hq).2 hi hiL hj hjL hu huB hv hvB hscaleQ
#print axioms eventually_interior_top_bound
end Erdos287
