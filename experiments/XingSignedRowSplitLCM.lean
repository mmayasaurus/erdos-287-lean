import XingSignedRowSplitWeight
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Cofactor LCM bounds imply exact cancellation of the whole signed
row even for growing cofactor ranges. -/
theorem xing_signed_row_split_lcm (S:Finset ℕ) (pos:ℕ→Bool) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M) (hK:¬p^e∣K)
    (hH:M/p^e≤H) (hpos:(S.filter (fun n=>p^e∣n∧pos n=true)).card*Nat.lcmUpto H<p)
    (hneg:(S.filter (fun n=>p^e∣n∧pos n=false)).card*Nat.lcmUpto H<p)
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
  have hw:∀ n∈V,D/n≤C:=by
    intro n hn
    have hpn:p^e∣n:=(Finset.mem_filter.mp hn).2
    have hnn:p^e≤n:=Nat.le_of_dvd (hS n (Finset.mem_filter.mp hn).1).1 hpn
    calc
      D/n≤D/p^e:=Nat.div_le_div_left hnn hp0
      _=C:=by dsimp [D];exact Nat.mul_div_cancel_left C hp0
  apply xing_signed_row_split_weight S pos p e K D hp he (fun n hn=>(hS n hn).1) hK hD0 (dvd_mul_right _ _) hd _ _ hgrid
  · calc
      _≤∑ n∈S.filter (fun n=>p^e∣n∧pos n=true),C:=Finset.sum_le_sum (fun n hn=>hw n (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2.1⟩))
      _=(S.filter (fun n=>p^e∣n∧pos n=true)).card*C:=by simp
      _<p:=hpos
  · calc
      _≤∑ n∈S.filter (fun n=>p^e∣n∧pos n=false),C:=Finset.sum_le_sum (fun n hn=>hw n (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2.1⟩))
      _=(S.filter (fun n=>p^e∣n∧pos n=false)).card*C:=by simp
      _<p:=hneg
#print axioms xing_signed_row_split_lcm
end
end Erdos287
