import SortedMixedPrimePairs
open scoped BigOperators
namespace Erdos287
/-- Active sites are injective and separated by their prime-power
spacing; a sufficiently short local partner radius makes the
partner assignment disjoint automatically. No global matching
search is needed within a single row. -/
theorem mixed_column_partner_disjoint (J:Finset ℕ) (Q s L:ℕ) (f:ℕ → ℕ)
    (hQ:0<Q)(hs:0<s)(hsep:2*L<Q*s)
    (hJ:∀ q∈J, f q≤Q*(s*q)+L∧Q*(s*q)≤f q+L):
    Set.InjOn (fun q=>(min (Q*(s*q)) (f q),max (Q*(s*q)) (f q))) J ∧
    (↑(J.image (fun q=>(min (Q*(s*q)) (f q),max (Q*(s*q)) (f q)))):Set (ℕ×ℕ)).PairwiseDisjoint
      (fun v=>({v.1,v.2}:Finset ℕ)) := by
  classical
  let g:=fun q:ℕ=>Q*(s*q)
  let e:=fun q:ℕ=>(min (g q) (f q),max (g q) (f q))
  have hset:∀ q∈J,∀ x∈({(e q).1,(e q).2}:Finset ℕ),x≤g q+L∧g q≤x+L:=by
    intro q hq x hx
    obtain ⟨h1,h2⟩:=hJ q hq
    by_cases h:g q≤f q
    · simp [e,min_eq_left h,max_eq_right h] at hx
      rcases hx with rfl|rfl
      · omega
      · exact ⟨h1,h2⟩
    · have h':f q≤g q:=by omega
      simp [e,min_eq_right h',max_eq_left h'] at hx
      rcases hx with rfl|rfl
      · exact ⟨h1,h2⟩
      · omega
  have hfar:∀ q r:ℕ,q < r → g q+2*L<g r:=by
    intro q r h
    have hqr:=Nat.mul_le_mul_left (Q*s) (show q+1≤r by omega)
    dsimp [g]
    nlinarith only [hqr,hsep]
  have hdis:∀ q∈J,∀ r∈J,q≠r → Disjoint ({(e q).1,(e q).2}:Finset ℕ) {(e r).1,(e r).2}:=by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨h1,h2⟩:=hset q hq x hx
    obtain ⟨h3,h4⟩:=hset r hr x hy
    rcases lt_or_gt_of_ne hne with h|h
    · have hh:=hfar q r h;omega
    · have hh:=hfar r q h;omega
  constructor
  · intro q hq r hr he
    by_contra hn
    change e q=e r at he
    have hh:=hdis q hq r hr hn
    exact (Finset.disjoint_left.mp hh) (by simp : (e q).1∈({(e q).1,(e q).2}:Finset ℕ)) (by rw [he];simp)
  · intro q hq r hr hne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hr
    exact hdis i hi k hk (fun h=>hne (congrArg e h))
#print axioms mixed_column_partner_disjoint
end Erdos287
