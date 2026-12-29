import SplitCompositeContact
import RoughAmbientPoly
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 400000
/-- Over an exponentially wide multiplier pool, all proper-power neighbor
contacts on an arbitrary composite slope have vanishing relative density.
No lower bound on the dyadic factor of the slope is needed. -/
theorem eventual_composite_proper_power_fraction (d L c C D:ℕ) (hd:0<d) (hC:0<C) :
    ∀ᶠ r:ℕ in atTop, ∀ M A K T:ℕ, ∀ S:Finset ℕ,
      2^(4*r)≤M → M≤2^(4*d*r) → 0<A → A≤M → K≤L*r^c →
      2^(4*r)≤T → M≤C*A*T →
      (∀ s∈S, ∃ m j z:ℕ, ∃ sg:Bool,
        1≤m ∧ m≤K ∧ 2≤j ∧ 2≤z ∧ z^j≤M ∧
        (A:ℤ)*s+(if sg then 1 else -1)=m*(z:ℤ)^j) →
      D*S.card≤T := by
  let J:=4*d
  let k:=4*d+2
  let b:=((2*J)^k)^((2*J)^k)
  filter_upwards [eventual_scaled_poly 1 0 b,
    eventual_scaled_poly 1 c (8*C*D*L*J),
    eventual_scaled_poly 1 (c+1) (8*D*L*(4*d)),
    eventually_ge_atTop (1:ℕ)] with r hb hpoly hpoly2 hr
  intro M A K T S hMlo hMhi hA hAM hK hT hscale hS
  letI : NeZero A := ⟨hA.ne'⟩
  let R:ℕ := (2*J)^A.primeFactors.card
  have hr0:0<r:=by omega
  have hJ:0<J:=by dsimp [J];omega
  have hk:0<k:=by dsimp [k];omega
  have hb':b≤2^r:=by simpa using hb
  have hRpow:R^k≤b*A:=composite_factor_power_saving A J k hJ hk
  have hR:R≤2^r:=by
    by_contra! h
    have hlt:(2^r)^k<R^k:=Nat.pow_lt_pow_left h hk.ne'
    have htop:R^k≤2^(r+4*d*r):=by
      rw [Nat.pow_add 2 r (4*d*r)]
      exact hRpow.trans (Nat.mul_le_mul hb' (hAM.trans hMhi))
    have hh:r+4*d*r≤r*k:=by dsimp [k];nlinarith only [hr0]
    rw [←pow_mul] at hlt
    exact (not_lt_of_ge (htop.trans (Nat.pow_le_pow_right (by decide) hh))) hlt
  let U:=@Finset.filter ℕ (fun s=>∃ m j z:ℕ, ∃ sg:Bool,
    1≤m ∧ m≤K ∧ 2≤j ∧ j≤J ∧ 2≤z ∧ z^j≤M ∧
    (A:ℤ)*s+(if sg then 1 else -1)=m*(z:ℤ)^j) (Classical.decPred _) S
  let V:=@Finset.filter ℕ (fun s=>∃ m j z:ℕ, ∃ sg:Bool,
    1≤m ∧ m≤K ∧ 2≤j ∧ J<j ∧ 2≤z ∧ z^j≤M ∧
    (A:ℤ)*s+(if sg then 1 else -1)=m*(z:ℤ)^j) (Classical.decPred _) S
  have hcover:S⊆U∪V:=by
    intro s hs
    obtain ⟨m,j,z,sg,hm,hmK,hj,hz,hpow,hc⟩:=hS s hs
    by_cases hjJ:j≤J
    · exact Finset.mem_union.mpr (Or.inl ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hs,m,j,z,sg,hm,hmK,hj,hjJ,hz,hpow,hc⟩))
    · exact Finset.mem_union.mpr (Or.inr ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨hs,m,j,z,sg,hm,hmK,hj,by omega,hz,hpow,hc⟩))
  have hU:=composite_small_exponent_contacts A M K J U
    (fun s hs => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs).2)
  let B:=2*K*J*R
  have hB:4*C*D*B≤2^(2*r):=by
    have hp:8*C*D*L*J*r^c≤2^r:=by simpa using hpoly
    calc
      _=8*C*D*J*K*R:=by dsimp [B];ring
      _≤8*C*D*J*(L*r^c)*2^r:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hR
      _=(8*C*D*L*J*r^c)*2^r:=by ring
      _≤2^r*2^r:=Nat.mul_le_mul_right _ hp
      _=2^(2*r):=by rw [←pow_add];congr 1;omega
  have hB' : 4*D*B≤T:=by
    have h : 1*(4*D*B)≤C*(4*D*B):=Nat.mul_le_mul_right (4*D*B) hC
    have hC' : C*(4*D*B)≤2^(2*r):=by convert hB using 1 <;> ring
    have h:=h.trans hC'
    have hc:4*D*B≤2^(2*r):=by simpa [mul_comm,mul_left_comm,mul_assoc] using h
    exact hc.trans ((Nat.pow_le_pow_right (by decide) (by omega:2*r≤4*r)).trans hT)
  have hB'' : 4*C*D*B≤M.sqrt:=by
    refine hB.trans (Nat.le_sqrt'.mpr ?_)
    calc
      (2^(2*r))^2=2^(4*r):=by rw [←pow_mul];congr 1;ring
      _≤M:=hMlo
  have hsmall:=power_contact_relative_budget M A T B C (2*D) hA hC hscale
    (by convert hB' using 1 <;> ring) (by convert hB'' using 1 <;> ring)
  have hU' : (2*D)*U.card≤T:=by
    refine (Nat.mul_le_mul_left (2*D) hU).trans ?_
    convert hsmall using 1 <;> dsimp [B,R] <;> ring
  have hroot:∀ z:ℕ,z^(J+1)≤M→z≤2^r:=by
    intro z hz
    by_contra! h
    have hl:(2^r)^(J+1)<z^(J+1):=Nat.pow_lt_pow_left h (by omega)
    have hh:2^(4*d*r)≤(2^r)^(J+1):=by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by dsimp [J];nlinarith only)
    exact (not_lt_of_ge (hz.trans (hMhi.trans hh))) hl
  have hV:=large_exponent_contact_budget A M K J (2^r) hA hroot V
    (fun s hs => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs).2)
  have hlog : Nat.log 2 M≤4*d*r:=by
    apply Nat.lt_succ_iff.mp
    apply Nat.log_lt_of_lt_pow (show M≠0 from (lt_of_lt_of_le (by positivity) hMlo).ne')
    exact hMhi.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hV' : (2*D)*V.card≤T:=by
    have h1 : (2*D)*(2*K*Nat.log 2 M*(2^r+1))≤8*D*L*(4*d)*r^(c+1)*2^r:=by
      rw [pow_succ]
      have h2 : 2^r+1≤2*2^r:=by
        have h:0<(2:ℕ)^r:=by positivity
        omega
      calc
        _≤(2*D)*(2*(L*r^c)*(4*d*r)*(2*2^r)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hlog) h2)
        _=_:=by ring
    have hp : 8*D*L*(4*d)*r^(c+1)≤2^r:=by simpa using hpoly2
    calc
      _≤_:=Nat.mul_le_mul_left _ hV
      _≤_:=h1
      _≤2^r*2^r:=Nat.mul_le_mul_right _ hp
      _=2^(2*r):=by rw [←pow_add];congr 1;omega
      _≤T:=(Nat.pow_le_pow_right (by decide) (by omega:2*r≤4*r)).trans hT
  have hsum:S.card≤U.card+V.card:=(Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hsum':(2*D)*S.card≤(2*D)*(U.card+V.card):=Nat.mul_le_mul_left _ hsum
  nlinarith only [hU',hV',hsum']
#print axioms eventual_composite_proper_power_fraction
end Erdos287
