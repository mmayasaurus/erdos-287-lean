import RobustReserveEffectiveLoss
open scoped BigOperators
namespace Erdos287
theorem effective_pruned_gap_sum_one (a M K N:ℕ) (J F:Finset ℕ) (c ε:ℝ)
    (ha:a≤M) (hK:0<K) (hKe:K%2=0)
    (hF:F⊆Finset.Icc a M) (hend:a∉F∧M∉F) (hsep:separatedHoles F)
    (hJ:J⊆Finset.Icc 1 N) (hJint:∀ j∈J,a<K*j∧K*j<M)
    (hm:(c+2*ε)*N≤(J.card:ℝ))
    (hsmall:((blockedMultipleHits J F K).card:ℝ)≤ε*N)
    (hrobust:∀ A⊆Finset.Icc 1 N,(c+ε)*N≤(A.card:ℝ)→∃ B⊆A,gridMass B=1)
    (hgrid:(gridMass (Finset.Icc a M\F)-1).den∣K)
    (hpos:0<gridMass (Finset.Icc a M\F)-1)
    (hupper:gridMass (Finset.Icc a M\F)-1<2/K):
    ∃ S⊆Finset.Icc a M,gapSafe S a M∧gridMass S=1:=by
  obtain ⟨A,hA,hmass⟩:=effective_dense_absorber_transfer J F K N hK c ε hJ hm hsmall hrobust
  let B:=A.image (fun j=>K*j)
  have hb:B⊆safeEvenBaseline (Finset.Icc a M) F ∅ a M:=
    (Finset.image_subset_image hA).trans (protected_multiple_safe_even J F a M K hKe hJint)
  have ht:=positive_one_grid_unit _ K hK hgrid hpos hupper
  have he:=even_reserve_exact_target a M F B ha hF hend hsep hb (hmass.trans ht.symm)
  exact ⟨Finset.Icc a M\(F∪B),Finset.sdiff_subset,he⟩

/-- A large forbidden set may miss every reserve site and neighbor.
Here 99 forbidden sites are disjoint from the neighborhoods of
1000,2000,3000. The effective loss is zero. -/
theorem effective_loss_fixture :
    (Finset.Icc 1 99).card=99 ∧
    (blockedMultipleHits ({1,2,3}:Finset ℕ) (Finset.Icc 1 99) 1000).card=0 ∧
    (protectedMultiplePool ({1,2,3}:Finset ℕ) (Finset.Icc 1 99) 1000).card=3:=by decide +kernel

#print axioms effective_pruned_gap_sum_one
#print axioms effective_loss_fixture
end Erdos287
