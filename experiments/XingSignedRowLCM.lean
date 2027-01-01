import XingSignedRowWeight
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Cofactor LCM bounds imply exact cancellation of the whole signed
row even for growing cofactor ranges. -/
theorem xing_signed_row_lcm (S:Finset ℕ) (pos:ℕ→Bool) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M) (hK:¬p^e∣K)
    (hH:M/p^e≤H) (hsmall:H*Nat.lcmUpto H<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  let V:=S.filter fun n=>p^e∣n
  let C:=Nat.lcmUpto H
  let D:=p^e*C
  have hp0:0<p^e:=pow_pos hp.pos _
  have hC0:0<C:=Nat.lcmUpto_pos H
  have hD0:0<D:=mul_pos hp0 hC0
  have hd:∀ n∈S,p^e∣n→n∣D:=by
    intro n hn hpn
    obtain ⟨j,rfl⟩:=hpn
    have hj0:0<j:=by have hh:0<p^e*j:=(hS _ hn).1; exact Nat.pos_of_ne_zero (fun h=>by simp [h] at hh)
    have hjH:j≤H:=((Nat.le_div_iff_mul_le hp0).mpr (by simpa [Nat.mul_comm] using (hS _ hn).2)).trans hH
    have hjC:j∣C:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hj0,hjH⟩)
    exact Nat.mul_dvd_mul_left _ hjC
  have hcof:∀ n∈V,0<n/p^e∧n/p^e≤H:=by
    intro n hn
    obtain ⟨hns,hd⟩:=Finset.mem_filter.mp hn
    exact ⟨Nat.div_pos (Nat.le_of_dvd (hS n hns).1 hd) hp0,(Nat.div_le_div_right (hS n hns).2).trans hH⟩
  have hi:Set.InjOn (fun n:ℕ=>n/p^e) (↑V:Set ℕ):=by
    intro n hn m hm heq
    have hnd: p^e∣n:=(Finset.mem_filter.mp hn).2
    have hmd: p^e∣m:=(Finset.mem_filter.mp hm).2
    have h1:=Nat.div_mul_cancel hnd
    have h2:=Nat.div_mul_cancel hmd
    change n/p^e=m/p^e at heq
    rw [heq] at h1
    exact h1.symm.trans h2
  have hc:V.card≤H:=by
    have h:=Finset.card_le_card_of_injOn (fun n:ℕ=>n/p^e) (s:=V) (t:=Finset.Icc 1 H)
      (fun n hn=>Finset.mem_Icc.mpr ⟨(hcof n hn).1,(hcof n hn).2⟩) hi
    rw [Nat.card_Icc] at h
    omega
  have hw:∀ n∈V,D/n≤C:=by
    intro n hn
    have hpn:p^e∣n:=(Finset.mem_filter.mp hn).2
    have hnn:p^e≤n:=Nat.le_of_dvd (hS n (Finset.mem_filter.mp hn).1).1 hpn
    calc
      D/n≤D/p^e:=Nat.div_le_div_left hnn hp0
      _=C:=by dsimp [D];exact Nat.mul_div_cancel_left C hp0
  apply xing_signed_row_weight S pos p e K D hp he (fun n hn=>(hS n hn).1) hK hD0 (dvd_mul_right _ _) hd _ hgrid
  calc
    _≤∑ n∈V,C:=Finset.sum_le_sum hw
    _=V.card*C:=by simp
    _≤H*C:=Nat.mul_le_mul_right _ hc
    _<p:=hsmall
#print axioms xing_signed_row_lcm
end
end Erdos287
