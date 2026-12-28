import RoughPartnerBudget
import OrdinaryContactProgression
open scoped BigOperators
namespace Erdos287
theorem rough_prime_progression_dyadic (X u A k j:ℕ) (P:Finset ℕ)
    (hA:0<A) (hj:16≤j) (hk:2*j≤k) (hX:2^(8*k)≤X)
    (hp:∀ p∈P,p.Prime∧3≤p) (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hc:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d) :
    (((Finset.range X).filter (fun i=>(u+A*i).Prime)).card:ℝ)≤
      33*(X:ℝ)/k:=by
  have hh:=many_prime_progression_sieve X u A (2^k) j (k-j) P hA hj
    (by omega) hp hbudget hcount (by rw [show j+(k-j)=k by omega]) hc
  have hkN:0<k:=by omega
  have hk0:0<(k:ℝ):=by exact_mod_cast hkN
  have hkn:0<((k-j:ℕ):ℝ):=by exact_mod_cast (show 0<k-j by omega)
  have hk2:(k:ℝ)≤2*((k-j:ℕ):ℝ):=by
    have hhh:k≤2*(k-j):=by omega
    exact_mod_cast hhh
  have hmain:16*(X:ℝ)/(k-j:ℕ)≤32*(X:ℝ)/k:=by
    apply (div_le_div_iff₀ hkn hk0).mpr
    nlinarith [mul_le_mul_of_nonneg_left hk2 (show (0:ℝ)≤X by positivity)]
  have hpow:k≤2^k:=by
    exact Nat.lt_two_pow_self.le
  have hpow2:2*(2^k:ℕ)^5≤2^(8*k):=by
    calc
      _≤2^k*(2^k)^5:=Nat.mul_le_mul_right _ (by omega)
      _=2^(6*k):=by rw [←pow_mul,←pow_add];congr 1;omega
      _≤_:=Nat.pow_le_pow_right (by decide) (by omega)
  have herror:k*((2^k:ℕ)^4+2^k)≤X:=by
    have h1:2^k≤(2^k:ℕ)^4:=by
      simpa only [pow_one] using Nat.pow_le_pow_right (by positivity :0<(2^k:ℕ)) (show 1≤4 by decide)
    calc
      _≤2^k*((2^k)^4+2^k):=Nat.mul_le_mul_right _ hpow
      _≤2^k*(2*(2^k)^4):=Nat.mul_le_mul_left _ (by omega)
      _=2*(2^k)^5:=by ring
      _≤X:=hpow2.trans hX
  have herr:((2^k:ℕ):ℝ)^4+((2^k:ℕ):ℝ)≤(X:ℝ)/k:=by
    apply (le_div_iff₀ hk0).mpr
    have he:((k:ℝ)*(((2^k:ℕ):ℝ)^4+((2^k:ℕ):ℝ)))≤X:=by exact_mod_cast herror
    linarith [show (((2^k:ℕ):ℝ)^4+((2^k:ℕ):ℝ))*k=(k:ℝ)*(((2^k:ℕ):ℝ)^4+((2^k:ℕ):ℝ)) by ring]
  apply hh.trans
  linarith [show 33*(X:ℝ)/k=32*(X:ℝ)/k+(X:ℝ)/k by ring]

theorem rough_contact_fixed_cofactor_bound (A m u T X k j:ℕ) (P:Finset ℕ) (σ:ℤ)
    (hA:0<A) (hm:0<m) (hσ:σ=1∨σ= -1)
    (hj:16≤j) (hk:2*j≤k) (hX:2^(8*k)≤X) (hpad:T/m+1≤X)
    (hp:∀ p∈P,p.Prime∧3≤p) (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hc:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d):
    ((signedContactSet A m u T σ).card:ℝ)≤33*(X:ℝ)/k := by
  classical
  let B:=signedContactSet A m u T σ
  by_cases hB:B.Nonempty
  · let i0:=B.min' hB
    obtain ⟨hi0,P0,hP0,hpr,hEq⟩:=(mem_signedContactSet A m u T i0 σ).mp (Finset.min'_mem B hB)
    have hmin:∀ i<T,(∃ P:ℕ,P.Prime∧(A:ℤ)*((u:ℤ)+(i:ℤ))+σ=m*P) → i0 ≤ i:=by
      intro i hi h
      obtain ⟨P,hp',hEq'⟩:=h
      apply Finset.min'_le B
      refine (mem_signedContactSet A m u T i σ).mpr ⟨hi,P,Finset.mem_range.mpr ?_,hp',hEq'⟩
      have hlt:A*(u+i)≤A*(u+T):=Nat.mul_le_mul_left _ (by omega)
      have hle:P≤m*P:=by simpa using Nat.mul_le_mul_right P (show 1≤m by omega)
      rcases hσ with rfl|rfl <;> exact_mod_cast (show (P:ℤ)<(A:ℤ)*(u+T)+2 by linarith)
    have hh:=contact_first_witness_progression A m u T i0 P0 σ hA hm hσ hEq hmin
    have hsub:(Finset.range (T/m+1)).filter (fun j=>(P0+A*j).Prime)⊆(Finset.range X).filter (fun j=>(P0+A*j).Prime):=by
      intro j hj
      obtain ⟨hj,hp⟩:=Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hpad),hp⟩
    have hc':(B.card:ℝ)≤(((Finset.range X).filter (fun j=>(P0+A*j).Prime)).card:ℝ):=by exact_mod_cast hh.trans (Finset.card_le_card hsub)
    exact hc'.trans (rough_prime_progression_dyadic X P0 A k j P hA hj hk hX hp hbudget hcount hc)
  · have hempty:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hB
    change (B.card:ℝ)≤_
    rw [hempty]
    simp
    positivity

theorem rough_contact_all_cofactors_signed (A u T K k j:ℕ) (P:Finset ℕ) (σ:ℤ)
    (hA:0<A) (hσ:σ=1∨σ= -1)
    (hj:16≤j) (hk:2*j≤k) (hX:2^(8*k)≤T/K+1)
    (hp:∀ p∈P,p.Prime∧3≤p) (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hc:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d):
    (((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T σ)).card:ℝ)≤
      (33/(k:ℝ))*((T:ℝ)*(∑ m∈Finset.Icc 1 K,(m:ℝ)⁻¹)+K) := by
  classical
  have hcard:= @Finset.card_biUnion_le ℕ ℕ _ (Finset.Icc 1 K) (fun m=>signedContactSet A m u T σ)
  have hcardR:(((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T σ)).card:ℝ)≤
      ∑ m∈Finset.Icc 1 K,((signedContactSet A m u T σ).card:ℝ):=by exact_mod_cast hcard
  apply hcardR.trans
  calc
    _≤∑ m∈Finset.Icc 1 K,33*((T/m+1:ℕ):ℝ)/k:=by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm1,hmK⟩:=Finset.mem_Icc.mp hm
      have hlen:2^(8*k)≤T/m+1:=hX.trans (Nat.add_le_add_right (Nat.div_le_div_left hmK hm1) _)
      exact rough_contact_fixed_cofactor_bound A m u T (T/m+1) k j P σ hA hm1 hσ hj hk hlen le_rfl hp hbudget hcount hc
    _≤∑ m∈Finset.Icc 1 K,(33/(k:ℝ))*((T:ℝ)/m+1):=by
      apply Finset.sum_le_sum
      intro m hm
      have hm0:0<m:=(Finset.mem_Icc.mp hm).1
      have hdiv:((T/m:ℕ):ℝ)≤(T:ℝ)/m:=by
        apply (le_div_iff₀ (by exact_mod_cast hm0)).mpr
        exact_mod_cast Nat.div_mul_le_self T m
      rw [Nat.cast_add,Nat.cast_one]
      calc
        _=(33/(k:ℝ))*(((T/m:ℕ):ℝ)+1):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=_:=by
      rw [←Finset.mul_sum]
      congr 1
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp

/-- Union the two possible signs, without assuming the bad sets
are disjoint. -/
theorem rough_contact_all_cofactors (A u T K k j:ℕ) (P:Finset ℕ)
    (hA:0<A) (hj:16≤j) (hk:2*j≤k) (hX:2^(8*k)≤T/K+1)
    (hp:∀ p∈P,p.Prime∧3≤p) (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hc:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d):
    ((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))).card:ℝ)≤
      (66/(k:ℝ))*((T:ℝ)*(∑ m∈Finset.Icc 1 K,(m:ℝ)⁻¹)+K) := by
  classical
  have h1:=rough_contact_all_cofactors_signed A u T K k j P 1 hA (Or.inl rfl) hj hk hX hp hbudget hcount hc
  have h2:=rough_contact_all_cofactors_signed A u T K k j P (-1) hA (Or.inr rfl) hj hk hX hp hbudget hcount hc
  have hU:((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
      ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))).card:ℝ)≤
      (((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1)).card:ℝ)+
      (((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1))).card:ℝ):=by
    exact_mod_cast Finset.card_union_le _ _
  calc
    _≤_:=hU
    _≤_:=add_le_add h1 h2
    _=_:=by ring

theorem rough_contact_relative_loss (A u T K k j b D:ℕ) (P:Finset ℕ)
    (hA:0<A) (hj:16≤j) (hk:2*j≤k) (hX:2^(8*k)≤T/K+1)
    (hK:K≤2^b) (hKT:K≤T) (hmargin:66*D*(b+2)≤k)
    (hp:∀ p∈P,p.Prime∧3≤p) (hbudget:(∑ p∈P,(1:ℝ)/p)≤1/4)
    (hcount:16*P.card≤2^j) (hc:∀ d,Odd d→(∀ p∈P,¬p∣d)→A.Coprime d):
    D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))).card)≤T := by
  classical
  let B:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))
  have hh:=rough_contact_all_cofactors A u T K k j P hA hj hk hX hp hbudget hcount hc
  change (B.card:ℝ)≤_ at hh
  have hsum:=harmonic_cofactor_upper K b hK
  have hT:0≤(T:ℝ):=by positivity
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hkt:(K:ℝ)≤T:=by exact_mod_cast hKT
  have hmarginR:66*(D:ℝ)*((b:ℝ)+2)≤k:=by exact_mod_cast hmargin
  have hbound:(B.card:ℝ)≤66/(k:ℝ)*((T:ℝ)*((b:ℝ)+2)):=by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm:=mul_le_mul_of_nonneg_left hsum hT
    nlinarith
  have hb:=mul_le_mul_of_nonneg_left hbound (show (0:ℝ)≤D by positivity)
  have he:(D:ℝ)*B.card≤T:=by
    have hd:=mul_le_mul_of_nonneg_right hmarginR hT
    have hdd:(D:ℝ)*(66/(k:ℝ)*((T:ℝ)*((b:ℝ)+2)))≤T:=by
      rw [show (D:ℝ)*(66/(k:ℝ)*((T:ℝ)*((b:ℝ)+2)))=(66*D*((b:ℝ)+2)*T)/k by ring]
      exact (div_le_iff₀ hk0).mpr (by simpa [mul_comm] using hd)
    exact hb.trans hdd
  exact_mod_cast he


#print axioms rough_prime_progression_dyadic
#print axioms rough_contact_relative_loss
end Erdos287

namespace Erdos287
theorem rough_partner_slope_avoidance (t e:ℕ) (ht:0<t):
    ∀ d,Odd d→(∀ p∈t.primeFactors,¬p∣d)→(2^e*t).Coprime d := by
  intro d ho hd
  apply Nat.Coprime.mul_left
  · exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left e
  · apply Nat.coprime_of_dvd'
    intro p hp hpt hpd
    have hm:p∈t.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hpt,ht.ne'⟩
    exact False.elim (hd p hm hpd)

theorem rough_partner_factor_card (t:ℕ) (ht:0<t):
    2^t.primeFactors.card≤t := by
  calc
    _=∏ _p∈t.primeFactors,(2:ℕ):=by simp
    _≤∏ p∈t.primeFactors,p:=by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    _≤t:=Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)

/-- A rough composite partner is a valid actual slope for the full
ordinary contact bound. The number-of-factors condition may be
discharged with rough_partner_factor_card. -/
theorem rough_partner_actual_contact (t e u T K k j b D:ℕ)
    (ht:0<t) (ho:Odd t) (hj:16≤j) (hk:2*j≤k)
    (hbudget:∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)
    (hcount:16*t.primeFactors.card≤2^j)
    (hX:2^(8*k)≤T/K+1) (hK:K≤2^b) (hKT:K≤T)
    (hmargin:66*D*(b+2)≤k):
    D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (2^e*t) m u T (-1)))).card)≤T := by
  have hp:∀ p∈t.primeFactors,p.Prime∧3≤p:=by
    intro p hm
    have hpr:=Nat.prime_of_mem_primeFactors hm
    refine ⟨hpr,?_⟩
    have hne:p≠2:=by
      intro he
      subst p
      exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
    have :=hpr.two_le
    omega
  exact rough_contact_relative_loss (2^e*t) u T K k j b D t.primeFactors
    (mul_pos (pow_pos (by decide) _) ht) hj hk hX hK hKT hmargin
    hp hbudget hcount (rough_partner_slope_avoidance t e ht)
#print axioms rough_partner_slope_avoidance
#print axioms rough_partner_factor_card
#print axioms rough_partner_actual_contact
end Erdos287
