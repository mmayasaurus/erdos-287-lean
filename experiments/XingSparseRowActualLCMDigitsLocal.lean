import XingRowLocalWidthExact
import XingNarrowExchangeActualLCMDigits
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- A local repair supported on an interval [a,a+L] cannot change
a missing prime-power row under the explicit sparsity and width
conditions. The two masks may have arbitrary common entries outside
the local interval because common entries cancel in signed mass. -/
theorem xing_local_sparse_row_actual_lcm_digits (A B U:Finset ℕ) (a L M K p e H r:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hK:¬p^e∣K) (k:ℕ)
    (hpk:p^k∣(((A\B)∪(B\A)).filter fun n=>p^e∣n).lcm (fun n=>n/p^e))
    (hbudget:r*((((A\B)∪(B\A)).filter fun n=>p^e∣n).lcm (fun n=>n/p^e)/((a+p^e-1)/p^e))<p^(k+1))
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hsmall:((A\B).filter (fun n=>p^e∣n)).card≤r)
    (hsmall':((B\A).filter (fun n=>p^e∣n)).card≤r)
    (hr:0<r) (hwidth:r*(max 1 ((a+L)/p^e-(a+p^e-1)/p^e))^r<(a+p^e-1)/p^e)
    (hlocal:∀ n∈(A\B)∪(B\A),a≤n∧n≤a+L):
    ∀ n∈U,p^e∣n→(n∈A↔n∈B) := by
  let V:=(A\B)∪(B\A)
  let X:=A\B
  let Y:=B\A
  have hX:X⊆V:=Finset.subset_union_left
  have hY:Y⊆V:=Finset.subset_union_right
  have hVU:V⊆U:=by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact hA (Finset.mem_sdiff.mp h).1
    · exact hB (Finset.mem_sdiff.mp h).1
  have hXY:Disjoint X Y:=Finset.disjoint_left.mpr (fun n hx hy=>(Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have hXd:X\Y=X:=Finset.sdiff_eq_self_iff_disjoint.mpr hXY
  have hYd:Y\X=Y:=Finset.sdiff_eq_self_iff_disjoint.mpr hXY.symm
  have hmass:(∑ n∈X,(1:ℚ)/n)-(∑ n∈Y,(1:ℚ)/n)=(∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n):=by
    have hs:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=A) (s₂:=B))
    have ht:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) (Finset.inter_subset_left (s₁:=B) (s₂:=A))
    have ha:A\(A∩B)=X:=by ext n;simp [X]
    have hb:B\(B∩A)=Y:=by ext n;simp [Y]
    rw [ha] at hs
    rw [hb,Finset.inter_comm B A] at ht
    linarith
  have hh:=xing_narrow_exchange_actual_lcm_digits X Y V M K p e H ((a+p^e-1)/p^e) (max 1 ((a+L)/p^e-(a+p^e-1)/p^e)) r
    hp he hX hY (fun n hn=>hU n (hVU hn)) hK k
    (by simpa only [hXd,hYd] using hpk) (by simpa only [hXd,hYd] using hbudget) (by rwa [hmass])
    (by rwa [hXd]) (by rwa [hYd]) (by omega) hr (le_max_left _ _) hwidth
    (fun n hn hd=>by
      have h:=xing_cofactor_span_exact a L (p^e) n (pow_pos hp.pos _) (hlocal n hn) hd
      exact ⟨h.1,by
        have hw:=le_max_right 1 ((a+L)/p^e-(a+p^e-1)/p^e)
        omega⟩)
  intro n hn hpn
  constructor
  · intro ha
    by_contra hb
    have hnX:n∈X:=Finset.mem_sdiff.mpr ⟨ha,hb⟩
    have hnY:= (hh n (hX hnX) hpn).mp hnX
    exact Finset.disjoint_left.mp hXY hnX hnY
  · intro hb
    by_contra ha
    have hnY:n∈Y:=Finset.mem_sdiff.mpr ⟨hb,ha⟩
    have hnX:= (hh n (hY hnY) hpn).mpr hnY
    exact Finset.disjoint_left.mp hXY hnX hnY
#print axioms xing_local_sparse_row_actual_lcm_digits
end
end Erdos287
