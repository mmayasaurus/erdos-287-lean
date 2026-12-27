import W1109
import PeerDyadicAdapter
import Mathlib.Data.Finset.Sort
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

/-- Transfer the public set-coverage convention to our theorem.
No restriction to a dyadic family is needed. -/
theorem w1109_set_coverage_exclusion (T:Finset ℕ) (hcard:2≤T.card)
    (hb:∀ d∈T,2≤d∧d≤w1109U)
    (hcov:∀ a∈T,∀ b∈T,∀ x,a≤x→x<b→x∈T∨x+1∈T):
    (∑ d∈T,(1:ℚ)/d)≠1 := by
  intro hsum
  let xs:=T.sort
  have hlen:2≤xs.length:=by simpa [xs] using hcard
  have hn:xs≠[]:=by intro h; simp [h] at hlen
  have hm:∃ M,xs.max?=some M:=by
    cases h:xs.max? with
    | none=>exact False.elim (hn (List.max?_eq_none_iff.mp h))
    | some m=>exact ⟨m,rfl⟩
  obtain ⟨M,hm⟩:=hm
  obtain ⟨hmem,hmax⟩:=List.max?_eq_some_iff.mp hm
  have hT:∀ d∈xs,d∈T:=by intro d hd;simpa [xs] using hd
  have hhi:M≤w1109U:=(hb M (hT M hmem)).2
  have ho:xs.Pairwise (· < ·):=T.sortedLT_sort.pairwise
  have hpos:∀ d∈xs,1<d:=fun d hd=>(hb d (hT d hd)).1
  have hu:unitSum xs=1:=by
    unfold unitSum
    change ((T.sort).map (fun d:ℕ=>(1:ℚ)/d)).sum=1
    rw [←List.sum_toFinset _ (T.sort_nodup (· ≤ ·)),Finset.sort_toFinset]
    exact hsum
  obtain ⟨pre,post,a,b,he,hgap⟩:=gap_at_least_three_w1109 xs M hm hhi hlen ho hpos hu
  have ha:a∈T:=hT a (by rw [he];simp)
  have hb':b∈T:=hT b (by rw [he];simp)
  rcases hcov a ha b hb' (a+1) (by omega) (by omega) with h|h
  · exact sorted_adjacent_no_between T pre post a b (a+1) he (by omega) h
  · exact sorted_adjacent_no_between T pre post a b (a+1+1) he (by omega) h

/-- Direct comparison to the occupied dyadic family in
Open Math Agents PR #387263. Their other hypotheses are unnecessary
in this range. This is not an upstream submission. -/
theorem w1109_dyadic_shell_exclusion (e:ℕ) (he:1≤e) (hE:e≤11479)
    (T:Finset ℕ) (hq:2^e∈T) (h3q:3*2^e∈T)
    (hb:∀ t∈T,2≤t∧t<4*2^e)
    (hcov:∀ a∈T,∀ b∈T,∀ x,a≤x→x<b→x∈T∨x+1∈T):
    (∑ d∈T,(1:ℚ)/d)≠1 := by
  have hq0:0<2^e:=by positivity
  have hcard:2≤T.card:=by
    have hh:({2^e,3*2^e}:Finset ℕ)⊆T:=by
      intro d hd
      simp only [Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl <;> assumption
    have hne:2^e≠3*2^e:=by omega
    have hh':=Finset.card_le_card hh
    simpa [hne] using hh'
  apply w1109_set_coverage_exclusion T hcard _ hcov
  intro d hd
  obtain ⟨hl,hu⟩:=hb d hd
  have hpow:2^e≤2^11479:=Nat.pow_le_pow_right (by decide) hE
  have hbound:4*(2:ℕ)^11479≤w1109U:=by decide +kernel
  exact ⟨hl,by omega⟩

theorem w1109_next_dyadic_shell_no_overlap (T:Finset ℕ)
    (h3q:3*2^11480∈T):¬(∀ t∈T,t≤w1109U) := by
  intro h
  have hh:=h _ h3q
  have hlarge:w1109U<3*(2:ℕ)^11480:=by decide +kernel
  omega

#print axioms w1109_set_coverage_exclusion
#print axioms w1109_dyadic_shell_exclusion
#print axioms w1109_next_dyadic_shell_no_overlap
end Erdos287
