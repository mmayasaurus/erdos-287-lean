import SelbergOddSquarefree
open scoped BigOperators
namespace Erdos287

/-- Two indices satisfying the same signed unit contact modulo a
cofactor necessarily differ by a multiple of that cofactor. -/
theorem contact_congruence (A m u i j:ℕ) (σ:ℤ)
    (hc:A.Coprime m) (hi:(m:ℤ)∣(A:ℤ)*((u:ℤ)+(i:ℤ))+σ)
    (hj:(m:ℤ)∣(A:ℤ)*(u+j)+σ) :
    i%m=j%m := by
  have hh:=dvd_sub hi hj
  have he:(A:ℤ)*((u:ℤ)+(i:ℤ))+σ-((A:ℤ)*(u+j)+σ)=(A:ℤ)*((i:ℤ)-j):=by ring
  rw [he] at hh
  have hmod:A*i≡A*j [MOD m]:=by
    apply Nat.ModEq.symm
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    rwa [mul_sub] at hh
  exact Nat.ModEq.cancel_left_of_coprime hc.symm hmod

/-- A contact with sign ±1 forces the cofactor coprime to the
slope, without an extra assumption. -/
theorem contact_slope_coprime_of_witness (A m s P:ℕ) (σ:ℤ)
    (hs:σ=1∨σ= -1) (he:(A:ℤ)*s+σ=m*P):A.Coprime m:=by
  let g:=Nat.gcd A m
  have hga:g∣A:=Nat.gcd_dvd_left _ _
  have hgm:g∣m:=Nat.gcd_dvd_right _ _
  have h1:(g:ℤ)∣(A:ℤ)*s:=dvd_mul_of_dvd_left (by exact_mod_cast hga) _
  have h2:(g:ℤ)∣(m:ℤ)*P:=dvd_mul_of_dvd_left (by exact_mod_cast hgm) _
  have h3: (g:ℤ)∣σ:=by
    have hh:=dvd_sub h2 h1
    convert hh using 1; linarith
  have hunit:g∣1:=by
    rcases hs with rfl|rfl
    · exact_mod_cast h3
    · have hh:(g:ℤ)∣(1:ℤ):=by simpa using dvd_neg.mpr h3
      exact_mod_cast hh
  exact Nat.dvd_one.mp hunit

noncomputable def signedContactSet (A m u T:ℕ) (σ:ℤ):Finset ℕ:=by
  classical
  exact (Finset.range T).filter (fun i:ℕ=>∃ P∈Finset.range (A*(u+T)+2),
       P.Prime∧(A:ℤ)*((u:ℤ)+(i:ℤ))+σ=m*P)

theorem mem_signedContactSet (A m u T i:ℕ) (σ:ℤ):
    i∈signedContactSet A m u T σ ↔ i<T ∧ ∃ P∈Finset.range (A*(u+T)+2),
       P.Prime∧(A:ℤ)*((u:ℤ)+(i:ℤ))+σ=m*P := by
  classical
  simp [signedContactSet]

/-- Parametrize all contacts for a fixed cofactor from their first
actual witness. The corresponding prime values grow with slope A. -/
theorem contact_first_witness_progression (A m u T i0 P0:ℕ) (σ:ℤ)
    (_hA:0<A) (hm:0<m) (hσ:σ=1∨σ= -1)
    (h0:(A:ℤ)*(u+i0)+σ=m*P0)
    (hmin:∀ i<T,(∃ P:ℕ,P.Prime∧(A:ℤ)*((u:ℤ)+(i:ℤ))+σ=m*P) → i0 ≤ i) :
    (signedContactSet A m u T σ).card≤
    ((Finset.range (T/m+1)).filter (fun j=>(P0+A*j).Prime)).card := by
  classical
  let B:=signedContactSet A m u T σ
  let C:Finset ℕ:=(Finset.range (T/m+1)).filter (fun j=>(P0+A*j).Prime)
  let f:ℕ→ℕ:=fun i=>(i-i0)/m
  have hc:=contact_slope_coprime_of_witness A m (u+i0) P0 σ hσ h0
  have hdata:∀ i∈B,i0 ≤ i ∧ m ∣ i-i0:=by
    intro i hi
    obtain ⟨hi,P,hP,hpr,hEq⟩:=(mem_signedContactSet A m u T i σ).mp hi
    have hle:=hmin i hi ⟨P,hpr,hEq⟩
    have hmod:=contact_congruence A m u i i0 σ hc
      (by rw [hEq];exact dvd_mul_right _ _) (by rw [h0];exact dvd_mul_right _ _)
    exact ⟨hle,Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)⟩
  have hinj:Set.InjOn f B:=by
    intro i hi j hj he
    have hi':=(hdata i hi)
    have hj':=(hdata j hj)
    have h1:=Nat.div_mul_cancel hi'.2
    have h2:=Nat.div_mul_cancel hj'.2
    change (i-i0)/m=(j-i0)/m at he
    rw [he] at h1
    omega
  have hsub:B.image f⊆C:=by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨hiT,P,hP,hpr,hEq⟩:=(mem_signedContactSet A m u T i σ).mp hi
    obtain ⟨hle,hdiv⟩:=hdata i hi
    have hmul:=Nat.div_mul_cancel hdiv
    have hiex:i=i0+m*f i:=by
      change (i-i0)/m*m=i-i0 at hmul
      dsimp [f]
      rw [mul_comm m,hmul]
      omega
    have hpp:P=P0+A*f i:=by
      have hz:(i:ℤ)=i0+(m:ℤ)*f i:=by exact_mod_cast hiex
      have hmul:(m:ℤ)*((P:ℤ)-(P0+A*f i:ℕ))=0:=by
        push_cast
        rw [hz] at hEq
        linear_combination h0-hEq
      have hm0:(m:ℤ)≠0:=by exact_mod_cast hm.ne'
      have h:= (mul_eq_zero.mp hmul).resolve_left hm0
      exact_mod_cast (sub_eq_zero.mp h)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),by rwa [←hpp]⟩
  rw [←Finset.card_image_of_injOn hinj]
  exact Finset.card_le_card hsub

#print axioms contact_congruence
#print axioms contact_slope_coprime_of_witness
#print axioms contact_first_witness_progression
end Erdos287

namespace Erdos287
/-- Every fixed cofactor contact injects into a progression of
length floor(T/m)+1; one can pad it to a uniform larger sieve length. -/
theorem contact_fixed_cofactor_bound (A m u T X k p q:ℕ) (σ:ℤ)
    (hA:0<A) (hm:0<m) (hσ:σ=1∨σ= -1)
    (hk:32≤k) (hX:2^(8*k)≤X) (hpad:T/m+1≤X)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (hc:∀ d,Odd d→¬p∣d→¬q∣d→A.Coprime d):
    ((signedContactSet A m u T σ).card:ℝ)≤81*(X:ℝ)/k := by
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
    exact hc'.trans (contact_prime_progression_dyadic X P0 A k p q hA hk hX hp hq hp3 hq5 hc)
  · have hempty:B=∅:=Finset.not_nonempty_iff_eq_empty.mp hB
    change (B.card:ℝ)≤_
    rw [hempty]
    simp
    positivity

#print axioms contact_fixed_cofactor_bound
end Erdos287

namespace Erdos287
/-- For a uniform dyadic level, summing the contact counts over
all cofactors produces the harmonic cofactor budget. -/
theorem contact_all_cofactors_signed (A u T K k p q:ℕ) (σ:ℤ)
    (hA:0<A) (hσ:σ=1∨σ= -1)
    (hk:32≤k) (hX:2^(8*k)≤T/K+1)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (hc:∀ d,Odd d→¬p∣d→¬q∣d→A.Coprime d):
    (((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T σ)).card:ℝ)≤
      (81/(k:ℝ))*((T:ℝ)*(∑ m∈Finset.Icc 1 K,(m:ℝ)⁻¹)+K) := by
  classical
  have hcard:= @Finset.card_biUnion_le ℕ ℕ _ (Finset.Icc 1 K) (fun m=>signedContactSet A m u T σ)
  have hcardR:(((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T σ)).card:ℝ)≤
      ∑ m∈Finset.Icc 1 K,((signedContactSet A m u T σ).card:ℝ):=by exact_mod_cast hcard
  apply hcardR.trans
  calc
    _≤∑ m∈Finset.Icc 1 K,81*((T/m+1:ℕ):ℝ)/k:=by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm1,hmK⟩:=Finset.mem_Icc.mp hm
      have hlen:2^(8*k)≤T/m+1:=hX.trans (Nat.add_le_add_right (Nat.div_le_div_left hmK hm1) _)
      exact contact_fixed_cofactor_bound A m u T (T/m+1) k p q σ hA hm1 hσ hk hlen le_rfl hp hq hp3 hq5 hc
    _≤∑ m∈Finset.Icc 1 K,(81/(k:ℝ))*((T:ℝ)/m+1):=by
      apply Finset.sum_le_sum
      intro m hm
      have hm0:0<m:=(Finset.mem_Icc.mp hm).1
      have hdiv:((T/m:ℕ):ℝ)≤(T:ℝ)/m:=by
        apply (le_div_iff₀ (by exact_mod_cast hm0)).mpr
        exact_mod_cast Nat.div_mul_le_self T m
      rw [Nat.cast_add,Nat.cast_one]
      calc
        _=(81/(k:ℝ))*(((T/m:ℕ):ℝ)+1):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _=_:=by
      rw [←Finset.mul_sum]
      congr 1
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp

/-- Union the two possible signs, without assuming the bad sets
are disjoint. -/
theorem contact_all_cofactors (A u T K k p q:ℕ)
    (hA:0<A) (hk:32≤k) (hX:2^(8*k)≤T/K+1)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (hc:∀ d,Odd d→¬p∣d→¬q∣d→A.Coprime d):
    ((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))).card:ℝ)≤
      (162/(k:ℝ))*((T:ℝ)*(∑ m∈Finset.Icc 1 K,(m:ℝ)⁻¹)+K) := by
  classical
  have h1:=contact_all_cofactors_signed A u T K k p q 1 hA (Or.inl rfl) hk hX hp hq hp3 hq5 hc
  have h2:=contact_all_cofactors_signed A u T K k p q (-1) hA (Or.inr rfl) hk hX hp hq hp3 hq5 hc
  have hU:((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
      ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))).card:ℝ)≤
      (((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1)).card:ℝ)+
      (((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1))).card:ℝ):=by
    exact_mod_cast Finset.card_union_le _ _
  calc
    _≤_:=hU
    _≤_:=add_le_add h1 h2
    _=_:=by ring

#print axioms contact_all_cofactors_signed
#print axioms contact_all_cofactors
end Erdos287

namespace Erdos287
/-- Dyadic blocks bound the harmonic sum by the number of scales,
without introducing a real logarithm or integral. -/
theorem harmonic_dyadic_upper (b:ℕ):
    ∑ m∈Finset.Icc 1 ((2:ℕ)^b),(m:ℝ)⁻¹≤(b:ℝ)+1 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    let N:ℕ:=2^b
    have hN:0<N:=by dsimp [N]; positivity
    have he:Finset.Icc 1 ((2:ℕ)^(b+1))=Finset.Icc 1 N∪Finset.Ioc N (2*N):=by
      rw [pow_succ']
      ext m
      simp only [Finset.mem_union,Finset.mem_Icc,Finset.mem_Ioc]
      dsimp [N] at *
      omega
    rw [he,Finset.sum_union]
    · have htail:∑ m∈Finset.Ioc N (2*N),(m:ℝ)⁻¹≤1:=by
        calc
          _≤∑ m∈Finset.Ioc N (2*N),(N:ℝ)⁻¹:=by
            apply Finset.sum_le_sum
            intro m hm
            rw [←one_div,←one_div]
            exact one_div_le_one_div_of_le (by exact_mod_cast hN) (by exact_mod_cast (Finset.mem_Ioc.mp hm).1.le)
          _=(N:ℝ)*(N:ℝ)⁻¹:=by
            have hcard:(Finset.Ioc N (2*N)).card=N:=by simp;omega
            simp [hcard]
          _=1:=mul_inv_cancel₀ (by exact_mod_cast hN.ne')
      change ∑ m∈Finset.Icc 1 N,(m:ℝ)⁻¹≤_ at ih
      push_cast
      linarith
    · exact Finset.disjoint_left.mpr (fun m hm hm' => by
        have h:= (Finset.mem_Icc.mp hm).2
        have h':=(Finset.mem_Ioc.mp hm').1
        omega)

theorem harmonic_cofactor_upper (K b:ℕ) (hK:K≤2^b):
    ∑ m∈Finset.Icc 1 K,(m:ℝ)⁻¹≤(b:ℝ)+1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Icc 1 K⊆Finset.Icc 1 ((2:ℕ)^b) from fun m hm=>Finset.mem_Icc.mpr
     ⟨(Finset.mem_Icc.mp hm).1,(Finset.mem_Icc.mp hm).2.trans hK⟩)
    (fun _ _ _=>by positivity)).trans (harmonic_dyadic_upper b)

/-- Uniform relative ordinary-contact loss. If k dominates the
cofactor log-scale, the blocked multiplier fraction is arbitrarily
small. Integer hypothesis avoids rounding errors. -/
theorem ordinary_contact_relative_loss (A u T K k p q b D:ℕ)
    (hA:0<A) (hk:32≤k) (hX:2^(8*k)≤T/K+1)
    (hK:K≤2^b) (hKT:K≤T) (hmargin:162*D*(b+2)≤k)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (hc:∀ d,Odd d→¬p∣d→¬q∣d→A.Coprime d):
    D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))).card)≤T := by
  classical
  let B:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m u T (-1)))
  have hh:=contact_all_cofactors A u T K k p q hA hk hX hp hq hp3 hq5 hc
  change (B.card:ℝ)≤_ at hh
  have hsum:=harmonic_cofactor_upper K b hK
  have hT:0≤(T:ℝ):=by positivity
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hkt:(K:ℝ)≤T:=by exact_mod_cast hKT
  have hmarginR:162*(D:ℝ)*((b:ℝ)+2)≤k:=by exact_mod_cast hmargin
  have hbound:(B.card:ℝ)≤162/(k:ℝ)*((T:ℝ)*((b:ℝ)+2)):=by
    apply hh.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm:=mul_le_mul_of_nonneg_left hsum hT
    nlinarith
  have hb:=mul_le_mul_of_nonneg_left hbound (show (0:ℝ)≤D by positivity)
  have he:(D:ℝ)*B.card≤T:=by
    have hd:=mul_le_mul_of_nonneg_right hmarginR hT
    have hdd:(D:ℝ)*(162/(k:ℝ)*((T:ℝ)*((b:ℝ)+2)))≤T:=by
      rw [show (D:ℝ)*(162/(k:ℝ)*((T:ℝ)*((b:ℝ)+2)))=(162*D*((b:ℝ)+2)*T)/k by ring]
      exact (div_le_iff₀ hk0).mpr (by simpa [mul_comm] using hd)
    exact hb.trans hdd
  exact_mod_cast he

#print axioms harmonic_dyadic_upper
#print axioms ordinary_contact_relative_loss
end Erdos287

namespace Erdos287
/-- Actual ordinary contact witnesses need no prescribed prime upper
bound; the natural bound in signedContactSet follows from the equation. -/
theorem signedContactSet_contains (A m u T i P:ℕ) (σ:ℤ)
    (hm:0<m) (hi:i<T) (hp:P.Prime) (hσ:σ=1∨σ= -1)
    (hEq:(A:ℤ)*((u:ℤ)+(i:ℤ))+σ=m*P):
    i∈signedContactSet A m u T σ := by
  apply (mem_signedContactSet A m u T i σ).mpr
  refine ⟨hi,P,Finset.mem_range.mpr ?_,hp,hEq⟩
  have hlt:A*(u+i)≤A*(u+T):=Nat.mul_le_mul_left _ (by omega)
  have hle:P≤m*P:=by simpa using Nat.mul_le_mul_right P (show 1≤m by omega)
  rcases hσ with rfl|rfl <;> exact_mod_cast (show (P:ℤ)<(A:ℤ)*(u+T)+2 by linarith)

/-- A two-prime contact slope has the required uniform coprimality
structure even if one of the two primes is 2 or both are equal. -/
theorem two_prime_slope_avoidance (p q e:ℕ) (hp:p.Prime) (hq:q.Prime):
    ∃ r s:ℕ,r.Prime∧s.Prime∧3≤r∧5≤s∧
      (∀ d, Odd d→¬r∣d→¬s∣d→(p^e*q).Coprime d) := by
  have hp2:=hp.two_le
  have hq2:=hq.two_le
  by_cases hp2':p=2
  · subst p
    by_cases hq2':q=2
    · subst q
      refine ⟨3,5,by decide,by decide,by decide,by decide,?_⟩
      intro d hd _ _
      have h:=Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat
      exact (h.pow_left e).mul_left h
    · by_cases hq3:q=3
      · subst q
        refine ⟨3,5,by decide,by decide,by decide,by decide,?_⟩
        intro d hd hr _
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat).pow_left e).mul_left (hq.coprime_iff_not_dvd.mpr hr)
      · have hq5:5≤q:=by have hh:=hq.eq_two_or_odd;omega
        refine ⟨3,q,by decide,hq,by decide,hq5,?_⟩
        intro d hd _ hs
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat).pow_left e).mul_left (hq.coprime_iff_not_dvd.mpr hs)
  · by_cases hq2':q=2
    · subst q
      by_cases hp3:p=3
      · subst p
        refine ⟨3,5,by decide,by decide,by decide,by decide,?_⟩
        intro d hd hr _
        exact ((hp.coprime_iff_not_dvd.mpr hr).pow_left e).mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat)
      · have hp5:5≤p:=by have hh:=hp.eq_two_or_odd;omega
        refine ⟨3,p,by decide,hp,by decide,hp5,?_⟩
        intro d hd _ hs
        exact ((hp.coprime_iff_not_dvd.mpr hs).pow_left e).mul_left (Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat)
    · by_cases hp3:p=3
      · by_cases hq3:q=3
        · subst p;subst q
          refine ⟨3,5,by decide,by decide,by decide,by decide,?_⟩
          intro d _ hr _
          have h:=hp.coprime_iff_not_dvd.mpr hr
          exact (h.pow_left e).mul_left h
        · have hq5:5≤q:=by have hh:=hq.eq_two_or_odd;omega
          refine ⟨p,q,hp,hq,by omega,hq5,?_⟩
          intro d _ hr hs
          exact ((hp.coprime_iff_not_dvd.mpr hr).pow_left e).mul_left (hq.coprime_iff_not_dvd.mpr hs)
      · have hp5:5≤p:=by have hh:=hp.eq_two_or_odd;omega
        refine ⟨q,p,hq,hp,by omega,hp5,?_⟩
        intro d _ hr hs
        exact ((hp.coprime_iff_not_dvd.mpr hs).pow_left e).mul_left (hq.coprime_iff_not_dvd.mpr hr)

theorem ordinary_contact_actual_slope (p q e u T K k b D:ℕ)
    (hp:p.Prime) (hq:q.Prime)
    (hk:32≤k) (hX:2^(8*k)≤T/K+1)
    (hK:K≤2^b) (hKT:K≤T) (hmargin:162*D*(b+2)≤k):
    D*((((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (p^e*q) m u T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet (p^e*q) m u T (-1)))).card)≤T := by
  obtain ⟨r,s,hr,hs,hr3,hs5,hc⟩:=two_prime_slope_avoidance p q e hp hq
  exact ordinary_contact_relative_loss (p^e*q) u T K k r s b D
    (mul_pos (pow_pos hp.pos _) hq.pos) hk hX hK hKT hmargin hr hs hr3 hs5 hc

#print axioms signedContactSet_contains
#print axioms two_prime_slope_avoidance
#print axioms ordinary_contact_actual_slope
end Erdos287
