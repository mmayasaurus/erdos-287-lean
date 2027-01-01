import XingSignedRowExact
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An integer weight representation and a bound on total absolute
weight suffice to make the signed high row exactly zero. -/
theorem xing_signed_row_weight (S:Finset ℕ) (pos:ℕ→Bool) (p e K D:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n) (hK:¬p^e∣K)
    (hD:0<D) (hpD:p^e∣D)
    (hd:∀ n∈S,p^e∣n→n∣D)
    (hsmall:∑ n∈S.filter (fun n=>p^e∣n),D/n<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  let V:=S.filter fun n=>p^e∣n
  let w:ℕ→ℤ:=fun n=>if pos n then (D/n:ℕ) else -(D/n:ℕ)
  let N:=∑ n∈V,w n
  have hl:(-(∑ n∈V,D/n:ℕ):ℤ)≤N:=by
    dsimp [N]
    push_cast
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro n hn
    cases h:pos n <;> simp [w,h] <;> positivity
  have hu:N≤(∑ n∈V,D/n:ℕ):=by
    dsimp [N]
    push_cast
    apply Finset.sum_le_sum
    intro n hn
    cases h:pos n <;> simp [w,h] <;> positivity
  have hsmall':(∑ n∈V,D/n:ℕ)<p:=hsmall
  have hsmallZ:(∑ n∈V,D/n:ℕ)<(p:ℤ):=by exact_mod_cast hsmall'
  have hN:-(p:ℤ)<N∧N<(p:ℤ):=by omega
  have hrow:xingSignedGridMass V pos=(N:ℚ)/D:=by
    unfold xingSignedGridMass
    dsimp [N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    have hnd:=hd n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
    have hn0:=hS n (Finset.mem_filter.mp hn).1
    have hm:((D/n:ℕ):ℚ)*(n:ℚ)=(D:ℚ):=by exact_mod_cast Nat.div_mul_cancel hnd
    have hnq:(n:ℚ)≠0:=by positivity
    have hDq:(D:ℚ)≠0:=by positivity
    have hm' : ((D : ℤ) / (n : ℤ) : ℤ) * (n:ℚ) = (D:ℚ) := by exact_mod_cast Nat.div_mul_cancel hnd
    cases hh:pos n <;> simp [w,hh] <;> field_simp <;> linarith
  have hz:=xing_signed_row_exact S pos p e K D N hp he hS hK hD hpD hN hrow hgrid
  rw [hrow,hz]
  simp
#print axioms xing_signed_row_weight
end
end Erdos287
