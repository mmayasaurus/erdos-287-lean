import LocalPartnerHoleBudget
open scoped BigOperators
namespace Erdos287
/-- Charge every failed window to all its distinct unusable sites.
If each window has H choices, the number of failures is
at most |Bad|/H, even for arbitrary correlated exceptions. -/
theorem strong_partner_window_budget (J Bad:Finset ℕ) (Q s L H:ℕ)
    (hsep:2*L<Q*s)(P:ℕ→Finset ℕ)
    (hP:∀ q∈J,H≤(P q).card)
    (hgeom:∀ q∈J,∀ x∈P q,x≤Q*(s*q)+L∧Q*(s*q)≤x+L):
    H*(J.filter (fun q=>¬(P q\Bad).Nonempty)).card≤Bad.card := by
  classical
  let F:=J.filter (fun q=>¬(P q\Bad).Nonempty)
  have hdis:(↑F:Set ℕ).PairwiseDisjoint P:=by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1:=hgeom q (Finset.mem_filter.mp hq).1 x hx
    have h2:=hgeom r (Finset.mem_filter.mp hr).1 x hy
    rcases lt_or_gt_of_ne hne with h|h
    · have hh:=Nat.mul_le_mul_left (Q*s) (show q+1≤r by omega)
      have hq':Q*(s*q)+2*L<Q*(s*r):=by nlinarith only [hh,hsep]
      omega
    · have hh:=Nat.mul_le_mul_left (Q*s) (show r+1≤q by omega)
      have hr':Q*(s*r)+2*L<Q*(s*q):=by nlinarith only [hh,hsep]
      omega
  have hsub:F.biUnion P⊆Bad:=by
    intro x hx
    obtain ⟨q,hq,hx⟩:=Finset.mem_biUnion.mp hx
    by_contra hn
    exact (Finset.mem_filter.mp hq).2 ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩
  have hsum:H*F.card≤∑ q∈F,(P q).card:=by
    have hh:=Finset.sum_le_sum (s:=F) (f:=fun _=>H) (g:=fun q=>(P q).card) (fun q hq=>hP q (Finset.mem_filter.mp hq).1)
    simpa [mul_comm] using hh
  rw [←Finset.card_biUnion hdis] at hsum
  exact hsum.trans (Finset.card_le_card hsub)
#print axioms strong_partner_window_budget
end Erdos287
