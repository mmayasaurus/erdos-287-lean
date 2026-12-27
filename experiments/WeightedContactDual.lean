import ContactDebtRoundedCore171
open scoped BigOperators
namespace Erdos287

/-- Nonnegative dual edge charges can overlap. Their summed cost is
bounded by the charges of the selected endpoints, with each edge charged
only once in the required total. -/
theorem weighted_gap_charge (S C : Finset ℕ) (a b : ℕ)
    (hg : gapSafe S a b) (hC : C ⊆ Finset.Ico a b)
    (w : ℕ → ℚ) (hw : ∀ i ∈ C, 0 ≤ w i) :
    (∑ i∈C,w i) ≤
      ∑ i∈C, ((if i∈S then w i else 0)+(if i+1∈S then w i else 0)) := by
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_Ico.mp (hC hi)
  have hc := hg.2.2 i h.1 h.2
  have hn := hw i hi
  rcases hc with hl|hr
  · rw [if_pos hl]
    split <;> linarith
  · rw [if_pos hr]
    split <;> linarith

def weightedSiteCharge (C : Finset ℕ) (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i∈C, ((if n=i then w i else 0)+(if n=i+1 then w i else 0))

theorem weighted_gap_site_charge (S C : Finset ℕ) (a b : ℕ)
    (hg : gapSafe S a b) (hC : C ⊆ Finset.Ico a b)
    (w : ℕ → ℚ) (hw : ∀ i ∈ C, 0 ≤ w i) :
    (∑ i∈C,w i)≤∑ n∈S,weightedSiteCharge C w n := by
  classical
  unfold weightedSiteCharge
  rw [Finset.sum_comm]
  have he : ∀ i∈C,(∑ n∈S,((if n=i then w i else 0)+(if n=i+1 then w i else 0)))=
      ((if i∈S then w i else 0)+(if i+1∈S then w i else 0)) := by
    intro i hi
    rw [Finset.sum_add_distrib]
    simp
  rw [Finset.sum_congr rfl he]
  exact weighted_gap_charge S C a b hg hC w hw

/-- Any partition into arithmetic groups can use independently
verified signed cost minima. Unlike the constant-contact certificate,
this permits individual edge weights and overlapping edges. -/
theorem weighted_gap_partition_lower {ι : Type*} (J : Finset ι)
    (S C : Finset ℕ) (R : ι → Finset ℕ) (a b : ℕ)
    (hg : gapSafe S a b) (hC : C⊆Finset.Ico a b)
    (w : ℕ→ℚ) (hw : ∀ i∈C,0≤w i)
    (hdis : (J : Set ι).PairwiseDisjoint R) (hcover : J.biUnion R=S)
    (l : ι→ℚ)
    (hl : ∀ j∈J,l j≤∑ n∈R j,((1:ℚ)/n-weightedSiteCharge C w n)) :
    (∑ j∈J,l j)+(∑ i∈C,w i)≤gridMass S := by
  classical
  have hlocal:=Finset.sum_le_sum hl
  rw [←Finset.sum_biUnion hdis,hcover,Finset.sum_sub_distrib] at hlocal
  have hgap:=weighted_gap_site_charge S C a b hg hC w hw
  unfold gridMass
  linarith

#print axioms weighted_gap_site_charge
#print axioms weighted_gap_partition_lower
end Erdos287
