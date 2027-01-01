import XingSignedRowExact
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- An integer weight representation and a bound on total absolute
weight suffice to make the signed high row exactly zero. -/
theorem xing_signed_row_balanced_weight (S:Finset ℕ) (pos:ℕ→Bool) (p e K D:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n) (hK:¬p^e∣K)
    (hD:0<D) (hpD:p^e∣D)
    (hd:∀ n∈S,p^e∣n→n∣D)
    (T E r:ℕ)
    (hcount:(S.filter (fun n=>p^e∣n∧pos n=true)).card=(S.filter (fun n=>p^e∣n∧pos n=false)).card)
    (hcard:(S.filter (fun n=>p^e∣n∧pos n=true)).card≤r)
    (hband:∀ n∈S,p^e∣n→T≤D/n∧D/n≤T+E)
    (hsize:r*E<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  let V:=S.filter fun n=>p^e∣n
  let w:ℕ→ℤ:=fun n=>if pos n then (D/n:ℕ) else -(D/n:ℕ)
  let N:=∑ n∈V,w n
  let P:=V.filter (fun n=>pos n=true)
  let Q:=V.filter (fun n=>pos n=false)
  have hpart:P∪Q=V:=by
    ext n
    simp only [P,Q,Finset.mem_union,Finset.mem_filter]
    cases pos n <;> simp
  have hdPT:Disjoint P Q:=Finset.disjoint_left.mpr (fun n hp ht=>by
    have h1:pos n=true:=(Finset.mem_filter.mp hp).2
    have h2:pos n=false:=(Finset.mem_filter.mp ht).2
    simp_all)

  have hP:∑ n∈P,w n=(∑ n∈P,D/n:ℕ):=by
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    simp [w,(Finset.mem_filter.mp hn).2]
  have hQ:∑ n∈Q,w n=-(∑ n∈Q,D/n:ℕ):=by
    push_cast
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simp [w,(Finset.mem_filter.mp hn).2]
  have hN':N=(∑ n∈P,D/n:ℕ)-(∑ n∈Q,D/n:ℕ):=by
    dsimp [N]
    rw [←hpart,Finset.sum_union hdPT,hP,hQ]
    ring
  have hc:P.card=Q.card:=by simpa only [P,Q,V,Finset.filter_filter] using hcount
  have hcr:P.card≤r:=by simpa only [P,V,Finset.filter_filter] using hcard
  have hbounds (F:Finset ℕ) (hf:F⊆V):F.card*T≤∑ n∈F,D/n ∧ (∑ n∈F,D/n)≤F.card*(T+E):=by
    constructor
    · calc
        _=∑ n∈F,T:=by simp
        _≤_:=Finset.sum_le_sum (fun n hn=>(hband n (Finset.mem_filter.mp (hf hn)).1 (Finset.mem_filter.mp (hf hn)).2).1)
    · calc
        _≤∑ n∈F,(T+E):=Finset.sum_le_sum (fun n hn=>(hband n (Finset.mem_filter.mp (hf hn)).1 (Finset.mem_filter.mp (hf hn)).2).2)
        _=_:=by simp
  have hBP:=hbounds P (Finset.filter_subset _ _)
  have hBQ:=hbounds Q (Finset.filter_subset _ _)
  rw [←hc] at hBQ
  have hPlo:(P.card*T:ℕ)≤∑ n∈P,D/n:=hBP.1
  have hQlo:(P.card*T:ℕ)≤∑ n∈Q,D/n:=hBQ.1
  have hPhi:(∑ n∈P,D/n)≤P.card*T+P.card*E:=by simpa only [Nat.mul_add] using hBP.2
  have hQhi:(∑ n∈Q,D/n)≤P.card*T+P.card*E:=by simpa only [Nat.mul_add] using hBQ.2
  have hbudget:P.card*E<p:=lt_of_le_of_lt (Nat.mul_le_mul_right _ hcr) hsize
  have hPloZ:((P.card*T:ℕ):ℤ)≤(∑ n∈P,D/n:ℕ):=by exact_mod_cast hPlo
  have hQloZ:((P.card*T:ℕ):ℤ)≤(∑ n∈Q,D/n:ℕ):=by exact_mod_cast hQlo
  have hPhiZ:((∑ n∈P,D/n:ℕ):ℤ)≤(P.card*T:ℕ)+(P.card*E:ℕ):=by exact_mod_cast hPhi
  have hQhiZ:((∑ n∈Q,D/n:ℕ):ℤ)≤(P.card*T:ℕ)+(P.card*E:ℕ):=by exact_mod_cast hQhi
  have hbudgetZ:((P.card*E:ℕ):ℤ)<p:=by exact_mod_cast hbudget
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
#print axioms xing_signed_row_balanced_weight
end
end Erdos287
