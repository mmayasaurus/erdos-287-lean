import XingSignedRowSplitWeight
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Actual changed-cofactor product bounds imply exact cancellation of the whole signed
row even for growing cofactor ranges. -/
theorem xing_signed_row_split_product_erase (S:Finset ℕ) (pos:ℕ→Bool) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M) (hK:¬p^e∣K)
    (hH:M/p^e≤H) (hH1:1≤H) (hpos:(S.filter (fun n=>p^e∣n∧pos n=true)).card*H^((S.filter fun n=>p^e∣n).card-1)<p)
    (hneg:(S.filter (fun n=>p^e∣n∧pos n=false)).card*H^((S.filter fun n=>p^e∣n).card-1)<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  let V:=S.filter fun n=>p^e∣n
  let C:=∏ n∈V,n/p^e
  let D:=p^e*C
  have hp0:0<p^e:=pow_pos hp.pos _
  have hC0:0<C:=by
    apply Finset.prod_pos
    intro n hn
    exact Nat.div_pos (Nat.le_of_dvd (hS n (Finset.mem_filter.mp hn).1).1 (Finset.mem_filter.mp hn).2) hp0
  have hD0:0<D:=mul_pos hp0 hC0
  have hd:∀ n∈S,p^e∣n→n∣D:=by
    intro n hn hpn
    obtain ⟨j,rfl⟩:=hpn
    have hj0:0<j:=by have hh:0<p^e*j:=(hS _ hn).1; exact Nat.pos_of_ne_zero (fun h=>by simp [h] at hh)
    have hjH:j≤H:=((Nat.le_div_iff_mul_le hp0).mpr (by simpa [Nat.mul_comm] using (hS _ hn).2)).trans hH
    have hh:p^e*j∈V:=Finset.mem_filter.mpr ⟨hn,dvd_mul_right _ _⟩
    have hdd:=Finset.dvd_prod_of_mem (fun n:ℕ=>n/p^e) hh
    rw [Nat.mul_div_cancel_left _ hp0] at hdd
    exact Nat.mul_dvd_mul_left _ hdd
  -- 

  have hw:∀ n∈V,D/n≤H^(V.card-1):=by
    intro n hn
    have hpn:p^e∣n:=(Finset.mem_filter.mp hn).2
    have hn0:0<n:=(hS n (Finset.mem_filter.mp hn).1).1
    have heq:n*(∏ m∈V.erase n,m/p^e)=D:=by
      dsimp [D,C]
      rw [←Finset.mul_prod_erase V (fun m:ℕ=>m/p^e) hn,←mul_assoc,Nat.mul_comm (p^e) (n/p^e),Nat.div_mul_cancel hpn]
    have heq':D/n=∏ m∈V.erase n,m/p^e:=by rw [←heq,Nat.mul_div_cancel_left _ hn0]
    rw [heq']
    calc
      _≤H^(V.erase n).card:=Finset.prod_le_pow_card _ _ _ (fun m hm=>(Nat.div_le_div_right (hS m (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1).2).trans hH)
      _=H^(V.card-1):=by rw [Finset.card_erase_of_mem hn]
  apply xing_signed_row_split_weight S pos p e K D hp he (fun n hn=>(hS n hn).1) hK hD0 (dvd_mul_right _ _) hd _ _ hgrid
  · calc
      _≤∑ n∈S.filter (fun n=>p^e∣n∧pos n=true),H^(V.card-1):=Finset.sum_le_sum (fun n hn=>hw n (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2.1⟩))
      _=(S.filter (fun n=>p^e∣n∧pos n=true)).card*H^(V.card-1):=by simp
      _<p:=hpos
  · calc
      _≤∑ n∈S.filter (fun n=>p^e∣n∧pos n=false),H^(V.card-1):=Finset.sum_le_sum (fun n hn=>hw n (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2.1⟩))
      _=(S.filter (fun n=>p^e∣n∧pos n=false)).card*H^(V.card-1):=by simp
      _<p:=hneg
#print axioms xing_signed_row_split_product_erase
end
end Erdos287
