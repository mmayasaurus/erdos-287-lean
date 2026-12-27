import ProtectedMultipleDensity
import OneUnitAbsorberTransfer
open scoped BigOperators
namespace Erdos287

/-- A robust exact unit-sum theorem needs only a cardinality
threshold. This is an explicitly conditional finite transfer,
not a formalization of Liu–Sawhney's analytic theorem. -/
theorem robust_dense_absorber_transfer (J F:Finset ℕ) (K N:ℕ)
    (hK:0<K) (c ε:ℝ)
    (hJ:J⊆Finset.Icc 1 N)
    (hm:(c+2*ε)*N≤(J.card:ℝ))
    (hF:3*(F.card:ℝ)≤ε*N)
    (hrobust:∀ A⊆Finset.Icc 1 N,(c+ε)*N≤(A.card:ℝ)→
      ∃ B⊆A,gridMass B=1):
    ∃ A⊆protectedMultiplePool J F K,
      gridMass (A.image (fun j=>K*j))=1/K:=by
  have hsub:protectedMultiplePool J F K⊆Finset.Icc 1 N:=(Finset.filter_subset _ _).trans hJ
  have hsize:=protected_density_transfer J F K N hK c ε hm hF
  obtain ⟨A,hA,h⟩:=hrobust _ hsub hsize
  exact ⟨A,hA,multiple_absorber_mass A K hK h⟩

/-- For even K, available interior multiples after pruning
forbidden sites and neighbors can be turned directly into a
safe even omission reserve. -/
theorem protected_multiple_safe_even (J F:Finset ℕ) (a M K:ℕ)
    (hK:K%2=0)
    (hJ:∀ j∈J,a<K*j∧K*j<M):
    ((protectedMultiplePool J F K).image (fun j=>K*j))⊆
      safeEvenBaseline (Finset.Icc a M) F ∅ a M:=by
  intro n hn
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hn
  obtain ⟨hjJ,hf,hf1,hf2⟩:=Finset.mem_filter.mp hj
  obtain ⟨ha,hM⟩:=hJ j hjJ
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha.le,hM.le⟩,?_,ha,hM⟩,?_⟩
  · rw [Nat.mul_mod,hK,zero_mul,Nat.zero_mod]
  · simpa using And.intro hf (And.intro hf1 hf2)

/-- Conditional complete construction: a robust density theorem
provides an exact cofactor unit, and the pruned even reserve is
safe for omission. The baseline must independently reach the
positive one-unit terminal grid and have separated holes. -/
theorem pruned_dense_gap_sum_one (a M K N:ℕ) (J F:Finset ℕ) (c ε:ℝ)
    (ha:a≤M) (hK:0<K) (hKe:K%2=0)
    (hF:F⊆Finset.Icc a M) (hend:a∉F∧M∉F) (hsep:separatedHoles F)
    (hJ:J⊆Finset.Icc 1 N) (hJint:∀ j∈J,a<K*j∧K*j<M)
    (hm:(c+2*ε)*N≤(J.card:ℝ)) (hsmall:3*(F.card:ℝ)≤ε*N)
    (hrobust:∀ A⊆Finset.Icc 1 N,(c+ε)*N≤(A.card:ℝ)→∃ B⊆A,gridMass B=1)
    (hgrid:(gridMass (Finset.Icc a M\F)-1).den∣K)
    (hpos:0<gridMass (Finset.Icc a M\F)-1)
    (hupper:gridMass (Finset.Icc a M\F)-1<2/K):
    ∃ S⊆Finset.Icc a M,gapSafe S a M∧gridMass S=1:=by
  obtain ⟨A,hA,hmass⟩:=robust_dense_absorber_transfer J F K N hK c ε hJ hm hsmall hrobust
  let B:=A.image (fun j=>K*j)
  have hb:B⊆safeEvenBaseline (Finset.Icc a M) F ∅ a M:=
    (Finset.image_subset_image hA).trans (protected_multiple_safe_even J F a M K hKe hJint)
  have ht:=positive_one_grid_unit _ K hK hgrid hpos hupper
  have he:=even_reserve_exact_target a M F B ha hF hend hsep hb (hmass.trans ht.symm)
  exact ⟨Finset.Icc a M\(F∪B),Finset.sdiff_subset,he⟩

#print axioms robust_dense_absorber_transfer
#print axioms pruned_dense_gap_sum_one
end Erdos287
