import MixedRadixExactCoverage
import PairChoiceArithmetic
open scoped BigOperators
namespace Erdos287

/-- Complete digit menus of capacity one select actual disjoint
pairs from a list, without enumerating all Boolean combinations. -/
theorem digit_pair_subset (zs:List (ℕ×ℕ)) (w:ℕ×ℕ→ℕ)
    (hn:zs.Nodup)
    (hc:digitComplete (zs.map fun z=>(w z,1))) :
    ∀ t ≤ digitSpan (zs.map fun z=>(w z,1)),
      ∃ F⊆zs.toFinset, ∑ z∈F,w z=t := by
  classical
  have aux : ∀ (ys:List (ℕ×ℕ)), ys.Nodup→∀ t,
      digitAttainable (ys.map fun z=>(w z,1)) t→
      ∃ F⊆ys.toFinset,∑ z∈F,w z=t := by
    intro ys
    induction ys with
    | nil =>
      intro hn t ht
      have hz:t=0:=ht
      exact ⟨∅,by simp,by simp [hz]⟩
    | cons y ys ih =>
      intro hy t ht
      have hy' := List.nodup_cons.mp hy
      obtain ⟨j,hj,x,hx,he⟩:=ht
      change j ≤ 1 at hj
      obtain ⟨F,hF,hs⟩:=ih hy'.2 x hx
      have hnot:y∉F:=fun hh=>hy'.1 (List.mem_toFinset.mp (hF hh))
      have hF' : F⊆(y::ys).toFinset:=by
        intro z hz
        simp only [List.toFinset_cons,Finset.mem_insert]
        exact Or.inr (hF hz)
      rcases (show j=0∨j=1 by omega) with h|h
      · refine ⟨F,hF',?_⟩
        simpa [h,hs] using he
      · refine ⟨insert y F,?_ ,?_⟩
        · rw [List.toFinset_cons]
          exact Finset.insert_subset_insert _ hF
        · rw [Finset.sum_insert hnot,hs]
          simpa [h,add_comm] using he
  intro t ht
  exact aux zs hn t (digit_complete_interval _ hc t ht)

/-- Exact mixed-weight correction runs transfer to real selections
and preserve both the high congruence and the gap rule. -/
theorem protected_mixed_radix (A P:Finset ℕ) (zs:List (ℕ×ℕ)) (w:ℕ×ℕ→ℕ) (g:ℚ)
    (M B a:ℕ) (hB:B ≤ M) (ha:0 < a)
    (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ z∈zs.toFinset,z.1∈safeEvenReserve P A a M∧z.2∈safeEvenReserve P A a M)
    (hdis:(↑zs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint (fun z=>({z.1,z.2}:Finset ℕ)))
    (hn:zs.Nodup) (hc:digitComplete (zs.map fun z=>(w z,1)))
    (hw:∀ z∈zs.toFinset,(1:ℚ)/z.1-1/z.2=(w z:ℚ)*g)
    (t:ℕ) (ht:t ≤ digitSpan (zs.map fun z=>(w z,1))) :
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈A,(1:ℚ)/d)-(∑ z∈zs.toFinset,(1:ℚ)/z.2)-t*g := by
  obtain ⟨F,hF,hs⟩:=digit_pair_subset zs w hn hc t ht
  obtain ⟨S,hSA,hsg,hsp,_,he⟩:=safe_pair_choice_arithmetic A P zs.toFinset F M B a
    hB ha hA hg hP hpar hsmooth hpass hE hdis hF
  have hsum : (∑ z∈F,((1:ℚ)/z.1-1/z.2))=t*g := by
    rw [Finset.sum_congr rfl (fun z hz=>hw z (hF hz)),←Finset.sum_mul]
    exact congrArg (fun k:ℚ=>k*g) (by exact_mod_cast hs)
  refine ⟨S,hSA,hsg,hsp,?_⟩
  rw [he ℚ (fun d=>(1:ℚ)/d),hsum]

#print axioms digit_pair_subset
#print axioms protected_mixed_radix
end Erdos287
