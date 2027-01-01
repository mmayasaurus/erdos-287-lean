import XingSignedLogRow
import XingRowRestoreGeometry
import XingShortExchangeDifference
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- If the high row has zero net mass and neighbor bits agree,
restoring its old choices preserves both exact total mass and gap
geometry. The theorem applies to arbitrary signed corrections. -/
theorem xing_restore_row_mass (A B:Finset ℕ) (a M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAb:∀ n∈A,0<n∧n≤M) (hBb:∀ n∈B,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H) (hH0:0<H) (hsize:7*(H:ℝ)<Real.log (p:ℝ))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hcontact:∀ i : ℕ,a ≤ i → i < M →
      (p^e∣i∧¬p^e∣(i+1)→(i+1∈A↔i+1∈B))∧
      (¬p^e∣i∧p^e∣(i+1)→(i∈A↔i∈B))):
    gapSafe ((B.filter fun n=>¬p^e∣n)∪(A.filter fun n=>p^e∣n)) a M ∧
      (∑ n∈(B.filter fun n=>¬p^e∣n)∪(A.filter fun n=>p^e∣n),(1:ℚ)/n)=∑ n∈B,(1:ℚ)/n := by
  let q:=p^e
  let S:=(A\B)∪(B\A)
  let R:=S.filter fun n=>q∣n
  let V:=A.filter fun n=>q∣n
  let W:=B.filter fun n=>q∣n
  have hs:∀ n∈S,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hAb n (Finset.mem_sdiff.mp h).1
    · exact hBb n (Finset.mem_sdiff.mp h).1
  have hgr:(xingSignedGridMass S (fun n=>decide (n∈A))).den∣K:=by
    rw [xing_signed_symmdiff_mass]
    exact hgrid
  have hz:xingSignedGridMass R (fun n=>decide (n∈A))=0:=
    xing_signed_log_row S (fun n=>decide (n∈A)) M K p e H hp he hs hK hH hH0 hsize hgr
  have hr:R=(V\W)∪(W\V):=by
    ext n
    simp [R,S,V,W]
    tauto
  have hsg:xingSignedGridMass R (fun n=>decide (n∈A))=
      xingSignedGridMass ((V\W)∪(W\V)) (fun n=>decide (n∈V)):=by
    rw [hr]
    unfold xingSignedGridMass
    apply Finset.sum_congr rfl
    intro n hn
    have hq:q∣n:=by
      rcases Finset.mem_union.mp hn with h|h
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
      · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    simp [V,hq]
  rw [hsg,xing_signed_symmdiff_mass] at hz
  refine ⟨xing_restore_row_geometry A B a M q hA hB hcontact,?_⟩
  let T:=B.filter fun n=>¬q∣n
  have hsplit:T∪W=B:=by ext n;simp [T,W];tauto
  have hdV:Disjoint T V:=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2)
  have hdW:Disjoint T W:=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2)
  change (∑ n∈T∪V,(1:ℚ)/n)=_
  rw [←hsplit,Finset.sum_union hdW,Finset.sum_union hdV]
  linarith
#print axioms xing_restore_row_mass
end
end Erdos287
