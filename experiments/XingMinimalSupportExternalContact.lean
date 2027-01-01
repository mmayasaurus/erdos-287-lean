import XingRestoreMinimalSupport
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Every changed missing logarithmic-height row in a minimum-support
correction has a changed adjacent site outside the row. -/
theorem xing_minimal_support_external_contact (A B:Finset ℕ) (a M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H) (hH0:0<H) (hsize:7*(H:ℝ)<Real.log (p:ℝ))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hmin:∀ C:Finset ℕ,(∀ n∈C,0<n∧n≤M)→gapSafe C a M→
      (∑ n∈C,(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n→
      ((A\B)∪(B\A)).card≤((A\C)∪(C\A)).card)
    (hchanged:∃ n:ℕ,p^e∣n∧¬(n∈A↔n∈B)):
    ∃ i:ℕ,a ≤ i ∧ i < M ∧
      ((p^e∣i∧¬p^e∣(i+1)∧¬(i+1∈A↔i+1∈B))∨
       (¬p^e∣i∧p^e∣(i+1)∧¬(i∈A↔i∈B))) := by
  by_contra! hc
  have hcontact:∀ i : ℕ, a ≤ i → i < M →
      (p^e∣i∧¬p^e∣(i+1)→(i+1∈A↔i+1∈B))∧
      (¬p^e∣i∧p^e∣(i+1)→(i∈A↔i∈B)) := by
    intro i hi hm
    have hh:=hc i hi hm
    tauto
  obtain ⟨n,hn,hne⟩:=hchanged
  exact hne (xing_restore_minimal_support A B a M K p e H hp he hA hB hAb hBb hK hH hH0 hsize hgrid hcontact hmin n hn)
#print axioms xing_minimal_support_external_contact
end
end Erdos287
