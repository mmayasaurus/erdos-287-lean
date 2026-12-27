import TripleFactorFixture
open Classical
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace Erdos287
/-- Large prime hypothesis makes the actual triple's signed mass
exactly zero rather than merely prime-integral. -/
theorem actual_three_carrier_exact_zero (S:Finset ℕ) (pos:ℕ→Bool)
    (p e a b c K H:ℕ) (hp:p.Prime) (he:0<e)
    (ha:0<a∧a<p∧a≤H) (hb:0<b∧b<p∧b≤H) (hc:0<c∧c<p∧c≤H)
    (hab:a≠b) (hac:a≠c) (hbc:b≠c)
    (h1:p^e*a∈S) (h2:p^e*b∈S) (h3:p^e*c∈S)
    (hS:∀ n∈S,0<n)
    (hother:∀ n∈S,n≠p^e*a→n≠p^e*b→n≠p^e*c→¬p^e∣n)
    (hK:¬p^e∣K) (hg:(signedGridMass S pos).den∣K)
    (hsize:3*H^2<p):
    signedGridMass {p^e*a,p^e*b,p^e*c} pos=0:=by
  let u:=p^e*a
  let v:=p^e*b
  let w:=p^e*c
  let x:ℤ:=changeSign (pos u)*a
  let y:ℤ:=changeSign (pos v)*b
  let z:ℤ:=changeSign (pos w)*c
  obtain ⟨k,hk,hfact,_⟩:=actual_three_carrier_factor S pos p e a b c K H hp he ha hb hc hab hac hbc h1 h2 h3 hS hother hK hg
  have hs:(3:ℤ)*(H:ℤ)^2<p:=by exact_mod_cast hsize
  have hpk:(0:ℤ)<p:=by exact_mod_cast hp.pos
  have hk0:|k|=0:=by
    by_contra h
    have h1:1≤|k|:=by have h2:=abs_nonneg k;omega
    nlinarith
  have hkz:k=0:=abs_eq_zero.mp hk0
  rw [hkz,zero_mul,add_zero] at hfact
  have hzero:changeSign (pos u)*(b:ℤ)*c+changeSign (pos v)*(a:ℤ)*c+changeSign (pos w)*(a:ℤ)*b=0:=by
    change (x+z)*(y+z)=z^2 at hfact
    dsimp [x,y,z] at hfact
    cases hu:pos u <;> cases hv:pos v <;> cases hw:pos w <;> simp [changeSign,hu,hv,hw] at hfact ⊢ <;> nlinarith
  have hp0:0<p^e:=pow_pos hp.pos _
  have huv:u≠v:=fun h=>hab (Nat.eq_of_mul_eq_mul_left hp0 h)
  have huw:u≠w:=fun h=>hac (Nat.eq_of_mul_eq_mul_left hp0 h)
  have hvw:v≠w:=fun h=>hbc (Nat.eq_of_mul_eq_mul_left hp0 h)
  change signedGridMass {u,v,w} pos=0
  unfold signedGridMass
  rw [Finset.sum_insert (by simp [huv,huw]),Finset.sum_insert (by simp [hvw]),Finset.sum_singleton]
  have hzeroQ:((changeSign (pos u)*(b:ℤ)*c+changeSign (pos v)*(a:ℤ)*c+changeSign (pos w)*(a:ℤ)*b:ℤ):ℚ)=0:=by exact_mod_cast hzero
  dsimp [u,v,w]
  dsimp [u,v,w] at hzeroQ
  cases hu:pos (p^e*a) <;> cases hv:pos (p^e*b) <;> cases hw:pos (p^e*c) <;>
    simp only [hu,hv,hw,changeSign,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast] at hzeroQ ⊢
  all_goals push_cast; field_simp [show (a:ℚ)≠0 by exact_mod_cast ha.1.ne',show (b:ℚ)≠0 by exact_mod_cast hb.1.ne',show (c:ℚ)≠0 by exact_mod_cast hc.1.ne',show (p:ℚ)≠0 by exact_mod_cast hp.ne_zero] <;> nlinarith
#print axioms actual_three_carrier_exact_zero
end Erdos287
