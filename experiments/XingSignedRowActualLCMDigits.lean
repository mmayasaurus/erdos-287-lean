import XingSignedRowActualCommon
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- Clearing only the LCM of the actual changed cofactors retains all
available prime-power cancellation digits. -/
theorem xing_signed_row_actual_lcm_digits (S:Finset ℕ) (pos:ℕ→Bool) (p e k K L r:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n) (hK:¬p^e∣K)
    (hL:0<L)
    (hl:∀ n∈S,p^e∣n→L≤n/p^e)
    (hpos:(S.filter (fun n=>p^e∣n∧pos n=true)).card≤r)
    (hneg:(S.filter (fun n=>p^e∣n∧pos n=false)).card≤r)
    (hpk:p^k∣(S.filter fun n=>p^e∣n).lcm (fun n=>n/p^e))
    (hsize:r*((S.filter fun n=>p^e∣n).lcm (fun n=>n/p^e)/L)<p^(k+1))
    (hgrid:(xingSignedGridMass S pos).den∣K) :
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0:=by
  let V:=S.filter fun n=>p^e∣n
  let C:=V.lcm (fun n=>n/p^e)
  have hprod:0<∏ n∈V,n/p^e:=Finset.prod_pos (fun n hn=>lt_of_lt_of_le hL (hl n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2))
  have hd:C∣∏ n∈V,n/p^e:=Finset.lcm_dvd_prod _ _
  have hC:0<C:=by
    by_contra! h
    have hc:C=0:=by omega
    rw [hc,zero_dvd_iff] at hd
    omega
  apply xing_signed_row_actual_common S pos p e k K C L r hp he hS hK hC hpk hL _ hl hpos hneg hsize hgrid
  intro n hn hpn
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hn,hpn⟩)
#print axioms xing_signed_row_actual_lcm_digits
end
end Erdos287
