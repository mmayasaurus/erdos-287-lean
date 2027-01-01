import XingRestoreDirectedMass
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A minimal exact correction cannot change any closed zero-mass
region. This captures entire contact components, not one row at a time. -/
theorem xing_restore_directed_minimal (A B R:Finset ℕ) (a M:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hmass:(∑ n∈A∩R,(1:ℚ)/n)=∑ n∈B∩R,(1:ℚ)/n)
    (hcontact:∀ i : ℕ,a ≤ i → i < M →
      (i∈R∧i+1∉R→¬(i∉A∧i∈B∧i+1∈A∧i+1∉B))∧
      (i∉R∧i+1∈R→¬(i∈A∧i∉B∧i+1∉A∧i+1∈B)))
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card):
    ∀ n∈R,(n∈A↔n∈B) := by
  let C:=(B\R)∪(A∩R)
  let S:=(A\B)∪(B\A)
  let Q:=(A\C)∪(C\A)
  have hC:=xing_restore_directed_mass A B R a M hA hB hmass hcontact
  have hc:∀ n∈C,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hBb n (Finset.mem_sdiff.mp h).1
    · exact hAb n (Finset.mem_inter.mp h).1
  have hR:Q=S\R:=by
    ext n
    by_cases hn:n∈R <;> simp [Q,S,C,hn] <;> tauto
  have hsub:Q⊆S:=by rw [hR];exact Finset.sdiff_subset
  have hcard:S.card≤Q.card:=hmin C hc hC.1 hC.2
  have heq:Q=S:=Finset.eq_of_subset_of_card_le hsub hcard
  intro n hn
  have hnot:n∉S:=by
    intro hm
    have hr:n∈Q:=heq.symm ▸ hm
    rw [hR] at hr
    exact (Finset.mem_sdiff.mp hr).2 hn
  have hh : (n∈A→n∈B)∧(n∈B→n∈A) := by simpa [S] using hnot
  exact ⟨hh.1,hh.2⟩
#print axioms xing_restore_directed_minimal
end
end Erdos287
