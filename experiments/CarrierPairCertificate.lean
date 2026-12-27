import OddCarrierPairFloor
import ActualSparseRows
open scoped BigOperators
namespace Erdos287

/-- Disjoint adjacent pairs and forced singleton sites yield an
exact mass lower certificate. Pair choices may depend on S, but
their charge cannot overlap any other pair or singleton. -/
theorem disjoint_pair_singleton_floor (S P F:Finset ℕ)
    (a M:ℕ) (ha:0<a) (hg:gapSafe S a M)
    (hP:∀ n∈P,a≤n∧n<M) (hF:F⊆S)
    (hsep:∀ n∈P,∀ m∈P,n≠m→n+1<m∨m+1<n)
    (hdis:∀ n∈P,n∉F∧n+1∉F):
    (∑ n∈P,(1:ℚ)/(n+1:ℕ))+gridMass F≤gridMass S:=by
  classical
  let f := fun n:ℕ=>if n∈S then n else n+1
  have hmem:∀ n∈P,f n∈S:=by
    intro n hn
    dsimp [f]
    split_ifs with h
    · exact h
    · exact (hg.2.2 n (hP n hn).1 (hP n hn).2).resolve_left h
  have hinj:Set.InjOn f ↑P:=by
    intro n hn m hm h
    by_contra hn'
    have hsep':=hsep n hn m hm hn'
    dsimp [f] at h
    split_ifs at h <;> omega
  have hfs:P.image f⊆S:=by
    intro n hn
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    exact hmem j hj
  have hd:Disjoint (P.image f) F:=by
    apply Finset.disjoint_left.mpr
    intro n hn hnf
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
    have h:=hdis j hj
    dsimp [f] at hnf
    split_ifs at hnf <;> tauto
  have hmass:(∑ n∈P,(1:ℚ)/(n+1:ℕ))≤gridMass (P.image f):=by
    unfold gridMass
    rw [Finset.sum_image hinj]
    apply Finset.sum_le_sum
    intro n hn
    have hn0:0<n:=ha.trans_le (hP n hn).1
    apply one_div_le_one_div_of_le
    · exact_mod_cast (show 0<f n by dsimp [f];split_ifs <;> omega)
    · exact_mod_cast (show f n≤n+1 by dsimp [f];split_ifs <;> omega)
  have hu: P.image f∪F⊆S:=Finset.union_subset hfs hF
  have hb:gridMass (P.image f∪F)≤gridMass S:=by
    unfold gridMass
    exact Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _=>by positivity)
  unfold gridMass at hb
  rw [Finset.sum_union hd] at hb
  change gridMass (P.image f)+gridMass F≤gridMass S at hb
  linarith

#print axioms disjoint_pair_singleton_floor
end Erdos287
