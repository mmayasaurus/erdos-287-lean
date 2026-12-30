import CompactDemandReflectionLimit
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- A congruence of pair sums of inverse cofactors is rational equality
once the prime is larger than the cross-product bound. -/
theorem inverse_pair_rational_rigidity (p K i j l n:ℕ) [Fact p.Prime]
    (hi:0 < i) (hj:0 < j) (hl:0 < l) (hn:0 < n)
    (hib:i≤K) (hjb:j≤K) (hlb:l≤K) (hnb:n≤K) (hp:2*K^3 < p)
    (he:(i:ZMod p)⁻¹+(j:ZMod p)⁻¹=(l:ZMod p)⁻¹+(n:ZMod p)⁻¹):
    (i+j)*l*n=(l+n)*i*j := by
  have hK:0 < K:=by omega
  have hKp:K < p:=by nlinarith [Nat.le_mul_self K]
  have unit (x:ℕ) (hx:0 < x) (hxb:x≤K):(x:ZMod p)≠0:=by
    intro h
    have hh: p∣x:=(ZMod.natCast_eq_zero_iff x p).mp h
    have hh':p≤x:=Nat.le_of_dvd hx hh
    omega
  have h1:(((i+j)*l*n:ℕ):ZMod p)=(((l+n)*i*j:ℕ):ZMod p):=by
    push_cast
    field_simp [unit i hi hib,unit j hj hjb,unit l hl hlb,unit n hn hnb] at he
    linear_combination he
  have H1:(i+j)*l*n≤2*K^3:=by
    calc
      _≤(K+K)*K*K:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hib hjb) hlb) hnb
      _=_:=by ring
  have H2:(l+n)*i*j≤2*K^3:=by
    calc
      _≤(K+K)*K*K:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hlb hnb) hib) hjb
      _=_:=by ring
  have hh:=congrArg ZMod.val h1
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (H1.trans_lt hp),Nat.mod_eq_of_lt (H2.trans_lt hp)] at hh
  exact hh

/-- Exact rational pair equality has a positive divisor factorization. -/
theorem reciprocal_sum_factor (a b i j:ℕ)
    (ha:0 < a) (hb:0 < b) (hi:0 < i) (hj:0 < j)
    (he:a*i*j=b*(i+j)):
    b < a*i ∧ b < a*j ∧ (a*i-b)*(a*j-b)=b^2 := by
  have h1:b < a*i:=by
    by_contra! h
    have hh:=Nat.mul_le_mul_right j h
    nlinarith [Nat.mul_pos hb hi]
  have h2:b < a*j:=by
    by_contra! h
    have hh:=Nat.mul_le_mul_right i h
    nlinarith [Nat.mul_pos hb hj]
  refine ⟨h1,h2,?_⟩
  zify [h1.le,h2.le] at he ⊢
  nlinarith [congrArg (fun x:ℤ => (a:ℤ)*x) he]

theorem reciprocal_collision_divisor_bound (A:Finset ℕ) (a b:ℕ) (ha:0 < a) (hb:0 < b)
    (h:∀ i∈A,∃ j:ℕ,0 < i∧0 < j∧a*i*j=b*(i+j)):
    A.card≤(b^2).divisors.card := by
  classical
  let f:ℕ→ℕ:=fun i=>a*i-b
  have hsub:A.image f⊆(b^2).divisors:=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨j,hi0,hj0,he⟩:=h i hi
    obtain ⟨hi',hj',hh⟩:=reciprocal_sum_factor a b i j ha hb hi0 hj0 he
    exact Nat.mem_divisors.mpr ⟨⟨a*j-b,hh.symm⟩,by positivity⟩
  have hinj:Set.InjOn f A:=by
    intro i hi j hj he
    obtain ⟨u,hi0,hu,hei⟩:=h i hi
    obtain ⟨v,hj0,hv,hej⟩:=h j hj
    have hip: b < a*i:=(reciprocal_sum_factor a b i u ha hb hi0 hu hei).1
    have hjp: b < a*j:=(reciprocal_sum_factor a b j v ha hb hj0 hv hej).1
    change a*i-b=a*j-b at he
    have he':a*i=a*j:=by omega
    exact Nat.eq_of_mul_eq_mul_left ha he'
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

#print axioms inverse_pair_rational_rigidity
#print axioms reciprocal_sum_factor
#print axioms reciprocal_collision_divisor_bound
end Erdos287
