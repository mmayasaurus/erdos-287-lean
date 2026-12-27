import ComplementaryRankAffine
open scoped BigOperators
namespace Erdos287
/-- A batch of certified local affine filters preserves every true
solution, even when references and moduli differ across ranks. -/
theorem complementary_batch_sound {I:Type*} [Fintype I] [DecidableEq I]
    (X:I→Finset ℕ) (x:I→ℕ) (r:I→I→ℕ) (w:ℕ→ℤ) (G:I→ℤ) (H:ℤ)
    (hx:∀ j,x j∈X j) (hm:∑ j,w (x j)=H)
    (hstep:∀ i j,j≠i→∀ d∈X j,G i∣w d-w (r i j)):
    ∀ i,x i∈(X i).filter (fun d=>G i∣H-w d-∑ j∈Finset.univ.erase i,w (r i j)) := by
  intro i
  exact complementary_menu_sound X x (r i) w i (G i) H hx hm (fun j hj=>hstep i j hj)

/-- Alternating affine pruning and geometric pruning can be repeated
any finite number of times. The proof does not require a particular
order of ranks or a common modulus. -/
theorem iterated_menu_pruning {I:Type*} [Fintype I] [DecidableEq I]
    (X:ℕ→I→Finset ℕ) (x:I→ℕ) (w:ℕ→ℤ) (H:ℤ)
    (r:ℕ→I→I→ℕ) (G:ℕ→I→ℤ)
    (hx:∀ i,x i∈X 0 i) (hm:∑ j,w (x j)=H)
    (hstep:∀ k i j,j≠i→∀ d∈X k j,G k i∣w d-w (r k i j))
    (htransfer:∀ k,(∀ i,x i∈(X k i).filter (fun d=>G k i∣H-w d-
      ∑ j∈Finset.univ.erase i,w (r k i j)))→∀ i,x i∈X (k+1) i):
    ∀ n i,x i∈X n i := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact htransfer n (complementary_batch_sound (X n) x (r n) w (G n) H ih hm (hstep n))

/-- Every strict pruning round decreases the total menu cardinality.
Thus a finite menu cannot undergo endlessly many strict rounds. -/
theorem menu_strict_card_decrease {I:Type*} [Fintype I] [DecidableEq I]
    (X Y:I→Finset ℕ) (hsub:∀ i,Y i⊆X i) (hne:∃ i,Y i≠X i):
    (∑ i,(Y i).card)<∑ i,(X i).card := by
  obtain ⟨i,hi⟩:=hne
  apply Finset.sum_lt_sum
  · intro j hj
    exact Finset.card_le_card (hsub j)
  · exact ⟨i,Finset.mem_univ i,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub i,hi⟩)⟩
#print axioms complementary_batch_sound
#print axioms iterated_menu_pruning
#print axioms menu_strict_card_decrease
end Erdos287

