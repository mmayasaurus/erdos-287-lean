import XingSignedRowBalancedLipschitz
import XingShortExchangeDifference
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- A missing log-height row has the same mass in both patterns,
independent of their gap geometry. -/
theorem xing_equal_mass_balanced_row (A B U:Finset ℕ) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hK:¬p^e∣K) (L r:ℕ) (hL:1≤L) (hH:M/p^e≤H) (hLH:L≤H)
    (hcount:((A\B).filter (fun n=>p^e∣n)).card=((B\A).filter (fun n=>p^e∣n)).card)
    (hcard:((A\B).filter (fun n=>p^e∣n)).card≤r)
    (hband:∀ n∈(A\B)∪(B\A),p^e∣n→L≤n/p^e)
    (hsize:r*((H-L)*((((A\B)∪(B\A)).filter fun n=>p^e∣n).card-1)*H^((((A\B)∪(B\A)).filter fun n=>p^e∣n).card-1-1))<p)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    (∑ n∈A∩(U.filter fun n=>p^e∣n),(1:ℚ)/n)=
      ∑ n∈B∩(U.filter fun n=>p^e∣n),(1:ℚ)/n := by
  let q:=p^e
  let S:=(A\B)∪(B\A)
  let R:=S.filter fun n=>q∣n
  let V:=A.filter fun n=>q∣n
  let W:=B.filter fun n=>q∣n
  have hs:∀ n∈S,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hU n (hA (Finset.mem_sdiff.mp h).1)
    · exact hU n (hB (Finset.mem_sdiff.mp h).1)
  have hgr:(xingSignedGridMass S (fun n=>decide (n∈A))).den∣K:=by
    rw [xing_signed_symmdiff_mass]
    exact hgrid
  have hP:S.filter (fun n=>p^e∣n∧decide (n∈A)=true)=(A\B).filter (fun n=>p^e∣n):=by
    ext n
    simp [S]
    tauto
  have hN:S.filter (fun n=>p^e∣n∧decide (n∈A)=false)=(B\A).filter (fun n=>p^e∣n):=by
    ext n
    simp [S]
    tauto
  have hz:xingSignedGridMass R (fun n=>decide (n∈A))=0:=
    xing_signed_row_balanced_lipschitz S (fun n=>decide (n∈A)) M K p e H hp he hs hK L r hL hH hLH (by rwa [hP,hN]) (by rwa [hP]) hband hsize hgr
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
  have heA:A∩(U.filter fun n=>q∣n)=V:=by ext n; simp [V]; tauto
  have heB:B∩(U.filter fun n=>q∣n)=W:=by ext n; simp [W]; tauto
  change (∑ n∈A∩(U.filter fun n=>q∣n),(1:ℚ)/n)=_
  rw [heA,heB]
  exact sub_eq_zero.mp hz
#print axioms xing_equal_mass_balanced_row
end
end Erdos287
