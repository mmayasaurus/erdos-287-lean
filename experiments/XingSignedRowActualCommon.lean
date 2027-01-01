import XingSignedRowMultidigitWeight
import Mathlib.NumberTheory.Chebyshev
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- A common multiple of actual changed cofactors suffices. Extra p-adic
digits in that common multiple increase the cancellation threshold. -/
theorem xing_signed_row_actual_common (S:Finset ℕ) (pos:ℕ→Bool) (p e k K C L r:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n) (hK:¬p^e∣K)
    (hC:0<C) (hpk:p^k∣C) (hL:0<L)
    (hd:∀ n∈S,p^e∣n→n/p^e∣C)
    (hl:∀ n∈S,p^e∣n→L≤n/p^e)
    (hpos:(S.filter (fun n=>p^e∣n∧pos n=true)).card≤r)
    (hneg:(S.filter (fun n=>p^e∣n∧pos n=false)).card≤r)
    (hsize:r*(C/L)<p^(k+1))
    (hgrid:(xingSignedGridMass S pos).den∣K) :
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0:=by
  let D:=p^e*C
  have hq:0<p^e:=pow_pos hp.pos _
  have hD:0<D:=mul_pos hq hC
  have hdD:∀ n∈S,p^e∣n→n∣D:=by
    intro n hn hpn
    have hh:=Nat.mul_dvd_mul_left (p^e) (hd n hn hpn)
    rw [Nat.mul_comm (p^e) (n/p^e),Nat.div_mul_cancel hpn] at hh
    exact hh
  have hpow:p^(e+k)∣D:=by
    rw [pow_add]
    exact Nat.mul_dvd_mul_left _ hpk
  have hw:∀ n∈S,p^e∣n→D/n≤C/L:=by
    intro n hn hpn
    have hh:p^e*L≤n:=by calc
      _≤p^e*(n/p^e):=Nat.mul_le_mul_left _ (hl n hn hpn)
      _=n:=by rw [Nat.mul_comm,Nat.div_mul_cancel hpn]
    calc
      D/n≤D/(p^e*L):=Nat.div_le_div_left hh (mul_pos hq hL)
      _=C/L:=by dsimp [D];exact Nat.mul_div_mul_left _ _ hq
  apply xing_signed_row_multidigit_weight S pos p e k K D hp he hS hK hD hpow hdD _ _ hgrid
  · calc
      _≤∑ n∈S.filter (fun n=>p^e∣n∧pos n=true), C/L:=Finset.sum_le_sum (fun n hn=>hw n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2.1)
      _=(S.filter (fun n=>p^e∣n∧pos n=true)).card*(C/L):=by simp
      _≤r*(C/L):=Nat.mul_le_mul_right _ hpos
      _<p^(k+1):=hsize
  · calc
      _≤∑ n∈S.filter (fun n=>p^e∣n∧pos n=false), C/L:=Finset.sum_le_sum (fun n hn=>hw n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2.1)
      _=(S.filter (fun n=>p^e∣n∧pos n=false)).card*(C/L):=by simp
      _≤r*(C/L):=Nat.mul_le_mul_right _ hneg
      _<p^(k+1):=hsize
#print axioms xing_signed_row_actual_common
end
end Erdos287
