import ThreeCofactorForbidden
import ShortPrimePhaseCover
import ForbiddenParityPhases
import AnchorMaximalEventually
open scoped BigOperators
namespace Erdos287
/-- Every good double-scale start forces a unit edge. An edge has a
fiber of at most h+1 starts. No correlation of primes is assumed. -/
theorem overlapping_prime_phase_budget (xs:List ℕ) (M h:ℕ)
    (hx:Counterexample xs) (hmax:∀ d∈xs,d≤M) (hM:48≤M)
    (T E1 E2:Finset ℕ)
    (hT:∀ t∈T,M<4*t ∧ 2*t+2*h+1≤M ∧
      (∃ a∈xs,a<2*t) ∧ (∃ b∈xs,2*t+2*h+1≤b))
    (P Q:ℕ→Prop) [DecidablePred P] [DecidablePred Q]
    (hp:∀ t∈T,¬P t→t∈E1) (hq:∀ t∈T,¬Q t→2*t+1∈E2)
    (hP:∀ t∈T,P t→∃ q,q.Prime∧t≤q∧q≤t+h)
    (hQ:∀ t∈T,Q t→∃ p,p.Prime∧2*t+1≤p∧p≤2*t+1+2*h) :
    T.card≤(oneGaps xs.toFinset 0 M).card*(h+1)+E1.card+E2.card := by
  apply double_scale_phase_budget T E1 E2 (oneGaps xs.toFinset 0 M) h P Q hp hq
  intro t ht hpt hqt
  obtain ⟨h1,h2,⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩:=hT t ht
  obtain ⟨q,hprq,hql,hqu⟩:=hP t ht hpt
  obtain ⟨p,hprp,hpl,hpu⟩:=hQ t ht hqt
  have hnp: p∉xs:=(three_cofactor_forbidden xs M p hx hmax hprp (by omega) (by omega)).1
  have hnq: 2*q∉xs:=(three_cofactor_forbidden xs M q hx hmax hprq (by omega) (by omega)).2.1
  have hpar:p%2=1:=Nat.odd_iff.mp (hprp.odd_of_ne_two (by omega))
  let L:=min p (2*q)
  let R:=max p (2*q)
  have hl:2*t≤L:=by dsimp [L]; omega
  have hr:R≤2*t+2*h+1:=by dsimp [R]; omega
  have hL:L∉xs.toFinset:=by dsimp [L]; rcases le_total p (2*q) with he|he <;> simp [min_eq_left,min_eq_right,he,hnp,hnq]
  have hR:R∉xs.toFinset:=by dsimp [R]; rcases le_total p (2*q) with he|he <;> simp [max_eq_left,max_eq_right,he,hnp,hnq]
  have hodd:(R-L)%2=1:=by dsimp [R,L]; omega
  obtain ⟨i,hil,hiu,his,hiss⟩:=opposite_holes_force_unit xs.toFinset L R
    (fun i hi hj=>by
      by_cases he:i+1=b
      · right; simpa [he] using hb
      · simpa using gap_two_internal_hit xs i hx.2.2.1 ⟨a,ha,by omega⟩ ⟨b,hb,by omega⟩) hL hR hodd
  -- Shift the witnessed edge to its left endpoint to preserve the fiber bound.
  -- oneGaps indexes right endpoints; a left endpoint at the very last site
  -- is impossible because R is a hole.
  have hstrict:i+1<R:=by
    by_contra! hn
    have he:i+1=R:=by omega
    exact hR (he ▸ hiss)
  refine ⟨i+1,?_,by omega,by omega⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hiss,by simpa using his⟩
#print axioms overlapping_prime_phase_budget
end Erdos287

