import Mathlib.Tactic
open scoped BigOperators
section
variable {I G : Type*} [DecidableEq I] [AddCommGroup G]
/-- Two nested masks with the same residue differ by a zero-sum subset. -/
theorem nested_residue_gap (w : I→G) (h : ℕ) (A B : Finset I)
    (hAB : A ⊂ B) (ht : ∑ i∈A,w i = ∑ i∈B,w i)
    (hz : ∀ S : Finset I, S.Nonempty → (∑ i∈S,w i)=0 → h≤S.card) :
    A.card+h≤B.card := by
  have hs : A⊆B := hAB.subset
  have hn : (B\A).Nonempty := by
    obtain ⟨i,hi,hia⟩ := Finset.exists_mem_notMem_of_card_lt_card (Finset.card_lt_card hAB)
    exact ⟨i,Finset.mem_sdiff.mpr ⟨hi,hia⟩⟩
  have he := Finset.sum_sdiff (f:=w) hs
  rw [←ht] at he
  have hzero : ∑ i∈B\A,w i=0 := by
    exact add_right_cancel (show (∑ i∈B\A,w i)+(∑ i∈A,w i)=0+(∑ i∈A,w i) by simpa using he)
  have hh := hz _ hn hzero
  rw [Finset.card_sdiff_of_subset hs] at hh
  have hcard := Finset.card_le_card hs
  omega
#print axioms nested_residue_gap
/-- On any strict chain of equal-residue masks, the ranks are separated. -/
theorem chain_residue_gap (w : I→G) (h : ℕ) (A : ℕ→Finset I) (T : G)
    (hc : StrictMono A) (ht : ∀ j,∑ i∈A j,w i=T)
    (hz : ∀ S : Finset I,S.Nonempty → (∑ i∈S,w i)=0 → h≤S.card)
    (j : ℕ) : (A 0).card+j*h≤(A j).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hk := nested_residue_gap w h (A j) (A (j+1)) (hc (Nat.lt_succ_self j)) ((ht j).trans (ht (j+1)).symm) hz
    rw [Nat.succ_mul]
    omega
#print axioms chain_residue_gap
end
