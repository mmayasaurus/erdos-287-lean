import XingSignedRowMultidigitExact
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An integer weight representation and a bound on total absolute
weight suffice to make the signed high row exactly zero. -/
theorem xing_signed_row_multidigit_weight (S:Finset ℕ) (pos:ℕ→Bool) (p e k K D:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n) (hK:¬p^e∣K)
    (hD:0<D) (hpD:p^(e+k)∣D)
    (hd:∀ n∈S,p^e∣n→n∣D)
    (hpos:∑ n∈S.filter (fun n=>p^e∣n∧pos n=true),D/n<p^(k+1))
    (hneg:∑ n∈S.filter (fun n=>p^e∣n∧pos n=false),D/n<p^(k+1))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  let V:=S.filter fun n=>p^e∣n
  let w:ℕ→ℤ:=fun n=>if pos n then (D/n:ℕ) else -(D/n:ℕ)
  let N:=∑ n∈V,w n
  let P:=V.filter (fun n=>pos n=true)
  let T:=V.filter (fun n=>pos n=false)
  have hpart:P∪T=V:=by
    ext n
    simp only [P,T,Finset.mem_union,Finset.mem_filter]
    cases pos n <;> simp
  have hdPT:Disjoint P T:=Finset.disjoint_left.mpr (fun n hp ht=>by
    have h1:pos n=true:=(Finset.mem_filter.mp hp).2
    have h2:pos n=false:=(Finset.mem_filter.mp ht).2
    simp_all)
  have hpos':∑ n∈P,D/n<p^(k+1):=by
    simpa only [P,V,Finset.filter_filter] using hpos
  have hneg':∑ n∈T,D/n<p^(k+1):=by
    simpa only [T,V,Finset.filter_filter] using hneg
  have hP:∑ n∈P,w n=(∑ n∈P,D/n:ℕ):=by
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    simp [w,(Finset.mem_filter.mp hn).2]
  have hT:∑ n∈T,w n=-(∑ n∈T,D/n:ℕ):=by
    push_cast
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp [w,(Finset.mem_filter.mp hn).2]
  have hN':N=(∑ n∈P,D/n:ℕ)-(∑ n∈T,D/n:ℕ):=by
    dsimp [N]
    rw [←hpart,Finset.sum_union hdPT,hP,hT]
    ring
  have hpz:(∑ n∈P,D/n:ℕ)<(p:ℤ)^(k+1):=by exact_mod_cast hpos'
  have hnz:(∑ n∈T,D/n:ℕ)<(p:ℤ)^(k+1):=by exact_mod_cast hneg'
  have hN:-(p:ℤ)^(k+1)<N∧N<(p:ℤ)^(k+1):=by omega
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
  have hz:=xing_signed_row_multidigit_exact S pos p e k K D N hp he hS hK hD hpD hN hrow hgrid
  rw [hrow,hz]
  simp
#print axioms xing_signed_row_multidigit_weight
end
end Erdos287
