import ActualContactDegrees
import OrdinaryPrimeRowTransfer
import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- Actual prime labels of retained vertices give a disjoint-row
partition of the contact cover. A local score bound for every
arithmetic-compatible row lifts to a global weighted exclusion. -/
theorem actual_contact_row_score (A C P:Finset ℕ) (a M:ℕ) (w:ℕ→ℚ)
    (label:ℕ→ℕ) (B:ℕ→ℚ)
    (hg:gapSafe A a M) (hC:∀ d∈C,a≤d ∧ d<M)
    (hw:∀ d∈C,0≤w d)
    (hlabel:∀ d∈C,label d∈P ∧ label (d+1)∈P)
    (hrow:∀ p∈P,(∑ n∈A.filter (fun n=>label n=p),∑ d∈C.filter (fun d=>d=n ∨ d+1=n),w d)≤B p)
    (hlarge:∑ p∈P,B p < ∑ d∈C,w d) :
    False := by
  classical
  let score:=fun n:ℕ=>∑ d∈C.filter (fun d=>d=n ∨ d+1=n),w d
  let X:=A.filter (fun n=>label n∈P)
  have hcover:∀ d∈C,d∈X ∨ d+1∈X:=by
    intro d hd
    rcases hg.2.2 d (hC d hd).1 (hC d hd).2 with h|h
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,(hlabel d hd).1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨h,(hlabel d hd).2⟩)
  have hsum:=weighted_contact_vertex_cover C X w hw hcover
  have he:(∑ n∈X,score n)=∑ p∈P,∑ n∈A.filter (fun n=>label n=p),score n:=by
    simp only [X,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hh:label n∈P
    · rw [if_pos hh,Finset.sum_eq_single (label n)]
      · simp
      · intro p hp hne; simp [Ne.symm hne]
      · simp [hh]
    · rw [if_neg hh]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      have hne:label n≠p:=fun h=>hh (h.symm ▸ hp)
      simp [hne]
  change (∑ d∈C,w d)≤∑ n∈X,score n at hsum
  rw [he] at hsum
  have hB: (∑ p∈P,∑ n∈A.filter (fun n=>label n=p),score n)≤∑ p∈P,B p:=Finset.sum_le_sum hrow
  exact (not_le_of_gt hlarge) (hsum.trans hB)
#print axioms actual_contact_row_score
end Erdos287
