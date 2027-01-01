import XingRowLocalWidthExact
import XingNarrowExchangeProductFrozen
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- A local repair supported on an interval [a,a+L] cannot change
a missing prime-power row under the explicit sparsity and width
conditions. The two masks may have arbitrary common entries outside
the local interval because common entries cancel in signed mass. -/
theorem xing_local_sparse_row_polynomial_frozen (A B U:Finset ℕ) (a L M K p e H r:ℕ)
    (hp:p.Prime) (he:0<e) (hA:A⊆U) (hB:B⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hK:¬p^e∣K) (hH:M/p^e≤H) (hH1:1≤H)
    (hbudget:r*H^(2*r-1)<p)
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
  have hc:((X∪Y).filter fun n=>p^e∣n).card≤2*r:=by
    rw [Finset.filter_union]
    have hh:=Finset.card_union_le (X.filter fun n=>p^e∣n) (Y.filter fun n=>p^e∣n)
    dsimp [X,Y] at hh ⊢
    omega
  have hpow:H^(((X∪Y).filter fun n=>p^e∣n).card-1)≤H^(2*r-1):=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpos':(X.filter fun n=>p^e∣n).card*H^(((X∪Y).filter fun n=>p^e∣n).card-1)<p:=
    lt_of_le_of_lt (Nat.mul_le_mul hsmall hpow) hbudget
  have hneg':(Y.filter fun n=>p^e∣n).card*H^(((X∪Y).filter fun n=>p^e∣n).card-1)<p:=
    lt_of_le_of_lt (Nat.mul_le_mul hsmall' hpow) hbudget
  have hh:=xing_narrow_exchange_product_frozen X Y V M K p e H ((a+p^e-1)/p^e) (max 1 ((a+L)/p^e-(a+p^e-1)/p^e)) r
    hp he hX hY (fun n hn=>hU n (hVU hn)) hK hH hH1
    (by simpa only [hXd,hYd] using hpos') (by simpa only [hXd,hYd] using hneg') (by rwa [hmass])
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
#print axioms xing_local_sparse_row_polynomial_frozen
end
end Erdos287
