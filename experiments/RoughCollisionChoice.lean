import QuotientCollisionAverage
import RoughDyadicPartner
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 300000
/-- Select the rough quotient from a positive proportion of the
physical window, with a small divisor-incidence budget against
any prescribed set of earlier sites. -/
theorem rough_dyadic_partner_avoid (Q q e T H M B C:ℕ) (S:Finset ℕ)
    (hH:0<H) (he:0<e)
    (hwide:32*(2*T.sqrt+1)≤H)
    (hhi:Q*q/2^e+210*H+1≤T)
    (hS:∀ x∈S,0<x∧x≤M∧x.divisors.card≤B)
    (hbudget:4*S.card*B≤H*C):
    ∃ t:ℕ,0<t∧Odd t∧t≤T∧
      (∑ p∈t.primeFactors,(1:ℝ)/p)≤1/4∧
      Q*q<2^e*t∧2^e*t≤Q*q+2^e*(210*H+1)∧
      (S.filter (fun x=>2^e*t∣x)).card≤C := by
  classical
  let d:=2^e
  let u:=Q*q/d
  let v:=u/210+1
  let t:=fun i:ℕ=>210*(v+i)+1
  have hd:0<d:=by dsimp [d];positivity
  have h1:u<210*v+1:=by
    dsimp [v]
    have hh:=Nat.div_add_mod u 210
    omega
  have h2:∀ i<H,t i≤u+210*H+1:=by
    intro i hi
    have hh:=Nat.mul_div_le u 210
    dsimp [t,v]
    omega
  let G:=(Finset.range H).filter (fun i=>∑ p∈(t i).primeFactors,(1:ℝ)/p≤1/4)
  have hG:H≤4*G.card:=rough_partner_density H v T hH hwide (fun i hi=>(h2 i hi).trans hhi)
  have hinj:Set.InjOn t (↑G:Set ℕ):=by
    intro i hi j hj heq
    dsimp [t] at heq
    omega
  obtain ⟨i,hi,hC⟩:=quotient_choose_low_collision G S t d M B C H hd hH hG hinj hS hbudget
  obtain ⟨hir,hcost⟩:=Finset.mem_filter.mp hi
  have hii:i<H:=Finset.mem_range.mp hir
  have htl:u<t i:=by dsimp [t];omega
  have htT:t i≤T:=(h2 i hii).trans hhi
  have hto:Odd (t i):=by exact ⟨105*(v+i),by dsimp [t];omega⟩
  have hdu:Q*q<d*(u+1):=by
    have hh:=Nat.div_add_mod (Q*q) d
    have hm:=Nat.mod_lt (Q*q) hd
    dsimp [u]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hdu':d*u≤Q*q:=Nat.mul_div_le _ _
  have hhi':d*t i≤Q*q+d*(210*H+1):=by
    calc
      _≤d*(u+210*H+1):=Nat.mul_le_mul_left d (h2 i hii)
      _=d*u+d*(210*H+1):=by ring
      _≤_:=Nat.add_le_add_right hdu' _
  exact ⟨t i,by dsimp [t];omega,hto,htT,hcost,hdu.trans_le (Nat.mul_le_mul_left d (Nat.succ_le_of_lt htl)),hhi',hC⟩

/-- One independently chosen low-collision quotient per column. -/
theorem rough_column_quotient_avoid_family (J:Finset ℕ) (Q W e T H M B C:ℕ) (S:Finset ℕ)
    (he:0<e) (hH:0<H) (hwide:32*(2*T.sqrt+1)≤H)
    (hJ:∀ q∈J,q≤2*W)
    (hhi:Q*(2*W)/2^e+210*H+1≤T)
    (hS:∀ x∈S,0<x∧x≤M∧x.divisors.card≤B)
    (hbudget:4*S.card*B≤H*C):
    ∃ t:ℕ→ℕ,∀ q∈J,0<t q∧Odd (t q)∧t q≤T∧
      (∑ p∈(t q).primeFactors,(1:ℝ)/p)≤1/4∧
      Q*q<2^e*t q∧2^e*t q≤Q*q+2^e*(210*H+1)∧
      (S.filter (fun x=>2^e*t q∣x)).card≤C := by
  classical
  have h:∀ q∈J,∃ t:ℕ,0<t∧Odd t∧t≤T∧
      (∑ p∈t.primeFactors,(1:ℝ)/p)≤1/4∧
      Q*q<2^e*t∧2^e*t≤Q*q+2^e*(210*H+1)∧
      (S.filter (fun x=>2^e*t∣x)).card≤C:=by
    intro q hq
    exact rough_dyadic_partner_avoid Q q e T H M B C S hH he hwide
      ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left Q (hJ q hq))) _) _).trans hhi) hS hbudget
  choose t ht using h
  exact ⟨fun q=>if hq:q∈J then t q hq else 1,fun q hq=>by simpa only [dif_pos hq] using ht q hq⟩
#print axioms rough_dyadic_partner_avoid
#print axioms rough_column_quotient_avoid_family
end Erdos287
