import XingRowRestoreMass
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A minimum-support correction cannot change a short row if all
external neighbor sites agree. Otherwise it can be restored at exactly
the same mass and with strictly fewer changed positions. -/
theorem xing_restore_minimal_support (A B:Finset ℕ) (a M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H) (hH0:0<H) (hsize:7*(H:ℝ)<Real.log (p:ℝ))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hcontact:∀ i : ℕ,a ≤ i → i < M →
      (p^e∣i∧¬p^e∣(i+1)→(i+1∈A↔i+1∈B))∧
      (¬p^e∣i∧p^e∣(i+1)→(i∈A↔i∈B)))
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card):
    ∀ n:ℕ,p^e∣n→(n∈A↔n∈B) := by
  let q:=p^e
  let C:=(B.filter fun n=>¬q∣n)∪(A.filter fun n=>q∣n)
  let S:=(A\B)∪(B\A)
  let R:=(A\C)∪(C\A)
  have hC:=xing_restore_row_mass A B a M K p e H hp he hA hB hAb hBb hK hH hH0 hsize hgrid hcontact
  have hc:∀ n∈C,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hBb n (Finset.mem_filter.mp h).1
    · exact hAb n (Finset.mem_filter.mp h).1
  have hR:R=S.filter (fun n=>¬q∣n):=by
    ext n
    by_cases hn:q∣n <;> simp [R,S,C,hn] <;> tauto
  have hsub:R⊆S:=by rw [hR];exact Finset.filter_subset _ _
  have hcard:S.card≤R.card:=hmin C hc hC.1 hC.2
  have heq:R=S:=Finset.eq_of_subset_of_card_le hsub hcard
  intro n hn
  have hnot:n∉S:=by
    intro hm
    have hr:n∈R:=heq.symm ▸ hm
    rw [hR] at hr
    exact (Finset.mem_filter.mp hr).2 hn
  have hh : (n∈A→n∈B)∧(n∈B→n∈A) := by simpa [S] using hnot
  exact ⟨hh.1,hh.2⟩
#print axioms xing_restore_minimal_support
end
end Erdos287
