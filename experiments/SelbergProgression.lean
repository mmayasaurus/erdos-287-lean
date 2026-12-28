import SelbergOptimalCoordinates
import Mathlib.Data.Nat.Totient
open scoped BigOperators
namespace Erdos287

/-- Exact cardinality of one residue in an initial segment. -/
theorem sieve_residue_progression_card (X D s:ℕ) (hD:0<D) (hs:s<D) :
    ((Finset.range X).filter (fun i=>i%D=s)).card=X/D+(if s<X%D then 1 else 0) := by
  classical
  let K:=X/D+(if s<X%D then 1 else 0)
  let f:=fun j:ℕ=>j*D+s
  have hX:=Nat.div_add_mod' X D
  have ht:=Nat.mod_lt X hD
  have hiff (j:ℕ):f j<X ↔ j<K := by
    dsimp [f,K]
    split_ifs with h
    · constructor
      · intro hj
        by_contra! hl
        have hm:=Nat.mul_le_mul_right D hl
        rw [Nat.add_mul,one_mul] at hm
        omega
      · intro hj
        have hm:=Nat.mul_le_mul_right D (show j≤X/D by omega)
        omega
    · constructor
      · intro hj
        by_contra! hl
        have hm:=Nat.mul_le_mul_right D hl
        simp only [add_zero] at hm
        omega
      · intro hj
        have hm:=Nat.mul_le_mul_right D (show j+1≤X/D by omega)
        rw [Nat.add_mul,one_mul] at hm
        omega
  have he:(Finset.range X).filter (fun i=>i%D=s)=(Finset.range K).image f:=by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,him⟩:=Finset.mem_filter.mp hi
      have hid:f (i/D)=i:=by dsimp [f];rw [←him,Nat.mul_comm];exact Nat.div_add_mod i D
      exact Finset.mem_image.mpr ⟨i/D,Finset.mem_range.mpr ((hiff _).mp (by rw [hid];exact Finset.mem_range.mp hi)),hid⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hiff _).mpr (Finset.mem_range.mp hj)),?_⟩
      simp [f,Nat.add_mod,Nat.mod_eq_of_lt hs]
  rw [he,Finset.card_image_of_injective,Finset.card_range]
  intro j k hj
  dsimp [f] at hj
  exact Nat.eq_of_mul_eq_mul_right hD (by omega)

theorem sieve_residue_progression_error (X D s:ℕ) (hD:0<D) (hs:s<D) :
    |(((Finset.range X).filter (fun i=>i%D=s)).card:ℚ)-(X:ℚ)/D|<1 := by
  rw [sieve_residue_progression_card X D s hD hs]
  have hX:=Nat.div_add_mod X D
  have ht:=Nat.mod_lt X hD
  have hDq:0<(D:ℚ):=by exact_mod_cast hD
  have hXq:(X:ℚ)=D*(X/D:ℕ)+ (X%D:ℕ):=by exact_mod_cast hX.symm
  have hrem: (0:ℚ)≤(X%D:ℕ) ∧ ((X%D:ℕ):ℚ)<D:=⟨by positivity,by exact_mod_cast ht⟩
  have he:(X:ℚ)/D=(X/D:ℕ)+((X%D:ℕ):ℚ)/D:=by
    apply (div_eq_iff (ne_of_gt hDq)).mpr
    rw [hXq]
    field_simp
  rw [he]
  split_ifs with h
  · push_cast
    have ht0:0<X%D:=by omega
    have hh: (0:ℚ)<((X%D:ℕ):ℚ)/D:=div_pos (by exact_mod_cast ht0) hDq
    have hh':((X%D:ℕ):ℚ)/D<1:=(div_lt_one hDq).mpr hrem.2
    rw [abs_lt]
    constructor <;> linarith
  · push_cast
    have hh: (0:ℚ)≤((X%D:ℕ):ℚ)/D:=div_nonneg hrem.1 hDq.le
    have hh':((X%D:ℕ):ℚ)/D<1:=(div_lt_one hDq).mpr hrem.2
    rw [abs_lt]
    constructor <;> linarith
#print axioms sieve_residue_progression_card
#print axioms sieve_residue_progression_error
end Erdos287

open scoped BigOperators
namespace Erdos287

theorem sieve_coprime_progression_residue (D p u:ℕ) (hD:0<D) (hp:0<p) (hcop:p.Coprime D) :
    ∃ s<D,∀ i:ℕ,D∣u+p*i ↔ i%D=s := by
  obtain ⟨z,hzp,hzD⟩:=Nat.chineseRemainder hcop u 0
  let Z:=z+p*D*u
  have hzmod:Z≡z [MOD p]:=by
    change (z+p*D*u)%p=z%p
    rw [show p*D*u=(D*u)*p by ring,Nat.add_mul_mod_self_right]
  have hzmodD:Z≡z [MOD D]:=by
    change (z+p*D*u)%D=z%D
    rw [show p*D*u=(p*u)*D by ring,Nat.add_mul_mod_self_right]
  have huZ:u≤Z:=by
    have hh:1≤p*D:=Nat.mul_pos hp hD
    have hh':u≤p*D*u:=by simpa using Nat.mul_le_mul_right u hh
    dsimp [Z];omega
  have hdiff:p∣Z-u:=by
    have hh:=hzmod.trans hzp
    have hh':Z-u≡u-u [MOD p]:=hh.sub_right huZ le_rfl
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using hh'
  obtain ⟨j,hj⟩:=hdiff
  have hZ:Z=u+p*j:=by omega
  have hj0:D∣u+p*j:=by
    rw [←hZ]
    have hh:=hzmodD.trans hzD
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using hh
  refine ⟨j%D,Nat.mod_lt _ hD,?_⟩
  intro i
  constructor
  · intro hi
    have he:u+p*i≡u+p*j [MOD D]:=by
      change (u+p*i)%D=(u+p*j)%D
      rw [Nat.mod_eq_zero_of_dvd hi,Nat.mod_eq_zero_of_dvd hj0]
    exact Nat.ModEq.cancel_left_of_coprime hcop.symm (Nat.ModEq.add_left_cancel Nat.ModEq.rfl he)
  · intro hi
    have he:i≡j [MOD D]:=hi
    have hh: u+p*i≡u+p*j [MOD D]:=Nat.ModEq.rfl.add (he.mul_left p)
    change (u+p*i)%D=(u+p*j)%D at hh
    rw [Nat.mod_eq_zero_of_dvd hj0] at hh
    exact Nat.dvd_of_mod_eq_zero hh

theorem sieve_coprime_progression_error (X D p u:ℕ) (hD:0<D) (hp:0<p) (hcop:p.Coprime D) :
    |(((Finset.range X).filter (fun i=>D∣u+p*i)).card:ℚ)-(X:ℚ)/D|<1 := by
  obtain ⟨s,hs,hh⟩:=sieve_coprime_progression_residue D p u hD hp hcop
  have he:(Finset.range X).filter (fun i=>D∣u+p*i)=(Finset.range X).filter (fun i=>i%D=s):=by
    ext i
    simp only [Finset.mem_filter]
    rw [hh i]
  rw [he]
  exact sieve_residue_progression_error X D s hD hs
#print axioms sieve_coprime_progression_residue
#print axioms sieve_coprime_progression_error
end Erdos287

open scoped BigOperators
open Finset
namespace Erdos287

noncomputable def reciprocalDensity : ArithmeticFunction ℝ where
  toFun:=fun n=>(n:ℝ)⁻¹
  map_zero':=by simp

theorem reciprocalDensity_mult : reciprocalDensity.IsMultiplicative := by
  constructor
  · change (1:ℝ)⁻¹=1; norm_num
  · intro a b _
    change ((a*b:ℕ):ℝ)⁻¹=(a:ℝ)⁻¹*(b:ℝ)⁻¹
    push_cast; rw [mul_inv]

/-- The progression itself is used as the weighted sieve support.
A positive slope makes its parameter map injective. -/
noncomputable def progressionSieve (X A u P:ℕ) (hP:Squarefree P) : BoundingSieve where
  support:=(range X).image (fun i=>u+A*i)
  prodPrimes:=P
  prodPrimes_squarefree:=hP
  weights:=fun _=>1
  weights_nonneg:=by intros; norm_num
  totalMass:=X
  nu:=reciprocalDensity
  nu_mult:=reciprocalDensity_mult
  nu_pos_of_prime:=by intro p hp _; change 0<(p:ℝ)⁻¹; exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime:=by
    intro p hp _
    change (p:ℝ)⁻¹<1
    rw [inv_lt_one₀ (by exact_mod_cast hp.pos)]
    exact_mod_cast hp.one_lt

theorem progression_sieve_remainder (X A u P:ℕ) (hP:Squarefree P)
    (hA:0<A) (hc:A.Coprime P) (d:ℕ) (hd:d∣P) :
    |(progressionSieve X A u P hP).rem d|<1 := by
  classical
  have hd0:0<d:=Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hP.ne_zero)
  have hcop:A.Coprime d:=hc.coprime_dvd_right hd
  let f:ℕ→ℕ:=fun i=>u+A*i
  have hinj:Function.Injective f:=by
    intro i j h
    dsimp [f] at h
    exact Nat.eq_of_mul_eq_mul_left hA (by omega)
  have he:(progressionSieve X A u P hP).multSum d =
      (((range X).filter (fun i=>d∣u+A*i)).card:ℝ):=by
    simp only [BoundingSieve.multSum,progressionSieve]
    rw [Finset.sum_image (fun _ _ _ _ h=>hinj h),←Finset.sum_filter]
    simp [f]
  have hq:=sieve_coprime_progression_error X d A u hd0 hA hcop
  have hr:|(((range X).filter (fun i=>d∣u+A*i)).card:ℝ)-(X:ℝ)/d|<1:=by
    have hcast:((|(((range X).filter (fun i=>d∣u+A*i)).card:ℚ)-(X:ℚ)/d|:ℚ):ℝ)<((1:ℚ):ℝ):= (Rat.cast_lt).mpr hq
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one] using hcast
  change |(progressionSieve X A u P hP).multSum d-(d:ℝ)⁻¹*(X:ℝ)|<1
  rw [he,mul_comm,←div_eq_mul_inv]
  exact hr

theorem progression_sieve_count (X A u P:ℕ) (hP:Squarefree P) (hA:0<A):
    (progressionSieve X A u P hP).siftedSum =
      (((range X).filter (fun i=>P.Coprime (u+A*i))).card:ℝ):=by
  classical
  have hinj:Function.Injective (fun i:ℕ=>u+A*i):=by
    intro i j h
    change u+A*i=u+A*j at h
    exact Nat.eq_of_mul_eq_mul_left hA (by omega)
  change (∑ d∈(range X).image (fun i=>u+A*i),if P.Coprime d then (1:ℝ) else 0)=_
  rw [Finset.sum_image (fun _ _ _ _ h=>hinj h),←Finset.sum_filter]
  simp

theorem progression_sieve_selberg_bound (X A u P:ℕ) (hP:Squarefree P) (hA:0<A)
    (hc:A.Coprime P) (T:Finset ℕ) (hT:T.Nonempty) (hsub:T⊆P.divisors)
    (hdown:∀ e∈T,∀ d,d∣e→d∈T):
    (((range X).filter (fun i=>P.Coprime (u+A*i))).card:ℝ)≤
      (X:ℝ)/(∑ d∈T,(progressionSieve X A u P hP).selbergTerms d)+(∑ d∈T,(d:ℝ))^2:=by
  let s:=progressionSieve X A u P hP
  have hh:=selberg_level_error_budget s T hT hsub hdown 1 (by norm_num)
    (fun d hd=>le_of_lt (progression_sieve_remainder X A u P hP hA hc d (Nat.dvd_of_mem_divisors hd)))
  rw [progression_sieve_count X A u P hP hA] at hh
  simpa [s,progressionSieve,reciprocalDensity] using hh

#print axioms reciprocalDensity_mult
#print axioms progression_sieve_remainder
#print axioms progression_sieve_count
#print axioms progression_sieve_selberg_bound
end Erdos287

namespace Erdos287
noncomputable def progressionSievePrimes (A z:ℕ) : Finset ℕ :=
  (Finset.Icc 2 z).filter (fun p=>p.Prime∧A.Coprime p)
noncomputable def progressionSieveModulus (A z:ℕ):ℕ:=
  ∏ p∈progressionSievePrimes A z,p

theorem progression_sieve_modulus_squarefree (A z:ℕ):
    Squarefree (progressionSieveModulus A z):=by
  unfold progressionSieveModulus
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hq).2.1).mpr hne
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1.squarefree

theorem progression_sieve_modulus_coprime (A z:ℕ):
    A.Coprime (progressionSieveModulus A z):=by
  unfold progressionSieveModulus
  exact Nat.Coprime.prod_right (fun p hp=>(Finset.mem_filter.mp hp).2.2)

theorem progression_sieve_small_divisors (A z d:ℕ) (hd:Squarefree d)
    (hz:d≤z) (hc:A.Coprime d):d∣progressionSieveModulus A z:=by
  have hsub:d.primeFactors⊆progressionSievePrimes A z:=by
    intro p hp
    have hpr:=Nat.prime_of_mem_primeFactors hp
    have hpd:=Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le,(Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hpd).trans hz⟩,hpr,hc.coprime_dvd_right hpd⟩
  rw [←Nat.prod_primeFactors_of_squarefree hd]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

theorem progression_sieve_terms_totient (X A u P:ℕ) (hP:Squarefree P)
    (d:ℕ) (hd:d∣P):
    (progressionSieve X A u P hP).selbergTerms d=(d.totient:ℝ)⁻¹:=by
  let s:=progressionSieve X A u P hP
  have hd0:0<d:=Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hP.ne_zero)
  have hφ:0<d.totient:=Nat.totient_pos.mpr hd0
  have hq:=Nat.totient_eq_mul_prod_factors d
  have hcast:=congrArg (fun x:ℚ=>(x:ℝ)) hq
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at hcast
  rw [BoundingSieve.selbergTerms_apply]
  change (d:ℝ)⁻¹ * (∏ p∈d.primeFactors,(1-(p:ℝ)⁻¹)⁻¹)=(d.totient:ℝ)⁻¹
  rw [hcast,mul_inv,Finset.prod_inv_distrib]

/-- A sieve level z uses exactly all squarefree integers up to z
coprime to A. No bound on the size of the actual sieve modulus is needed. -/
theorem progression_sieve_level (X A u z:ℕ) (hA:0<A) (hz:0<z):
    let P:=progressionSieveModulus A z
    (((Finset.range X).filter (fun i=>P.Coprime (u+A*i))).card:ℝ)≤
      (X:ℝ)/(∑ d∈(Finset.Icc 1 z).filter (fun d=>Squarefree d∧A.Coprime d),(d.totient:ℝ)⁻¹)+(z:ℝ)^4:=by
  classical
  dsimp
  let P:=progressionSieveModulus A z
  let T:Finset ℕ:=(Finset.Icc 1 z).filter (fun d=>Squarefree d∧A.Coprime d)
  have hP:=progression_sieve_modulus_squarefree A z
  have hc:=progression_sieve_modulus_coprime A z
  have hT:T.Nonempty:=⟨1,by simp [T,Nat.one_le_of_lt hz]⟩
  have hsub:T⊆P.divisors:=by
    intro d hd
    obtain ⟨hmem,hs,hc⟩:=Finset.mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨progression_sieve_small_divisors A z d hs (Finset.mem_Icc.mp hmem).2 hc,hP.ne_zero⟩
  have hdown:∀ e∈T,∀ d,d∣e→d∈T:=by
    intro e he d hd
    obtain ⟨hm,hs,hc'⟩:=Finset.mem_filter.mp he
    have h0:0<e:=(Finset.mem_Icc.mp hm).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
       ⟨Nat.pos_of_dvd_of_pos hd h0,(Nat.le_of_dvd h0 hd).trans (Finset.mem_Icc.mp hm).2⟩,Squarefree.squarefree_of_dvd hd hs,hc'.coprime_dvd_right hd⟩
  have hh:=progression_sieve_selberg_bound X A u P hP hA hc T hT hsub hdown
  have he:(∑ d∈T,(progressionSieve X A u P hP).selbergTerms d)=∑ d∈T,(d.totient:ℝ)⁻¹:=by
    apply Finset.sum_congr rfl
    intro d hd
    exact progression_sieve_terms_totient X A u P hP d (Nat.dvd_of_mem_divisors (hsub hd))
  rw [he] at hh
  apply hh.trans
  apply add_le_add_right
  have hcard:T.card≤z:=(Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hsum:∑ d∈T,(d:ℝ)≤(z:ℝ)^2:=by
    calc
      _≤∑ d∈T,(z:ℝ):=by
        apply Finset.sum_le_sum
        intro d hd
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      _=(T.card:ℝ)*z:=by simp
      _≤_:=by rw [pow_two]; gcongr
  have hp:=pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>by positivity)) hsum 2
  simpa [←pow_mul] using hp

#print axioms progression_sieve_level
end Erdos287

namespace Erdos287
/-- Large primes in a progression survive the finite sieve.
The small prime values contribute at most z exceptional indices. -/
theorem progression_prime_count_upper (X A u z:ℕ) (hA:0<A) (hz:0<z):
    (((Finset.range X).filter (fun i=>(u+A*i).Prime)).card:ℝ)≤
      (X:ℝ)/(∑ d∈(Finset.Icc 1 z).filter (fun d=>Squarefree d∧A.Coprime d),(d.totient:ℝ)⁻¹)+(z:ℝ)^4+z := by
  classical
  let P:=progressionSieveModulus A z
  let B:Finset ℕ:=(Finset.range X).filter (fun i=>(u+A*i).Prime)
  let C:Finset ℕ:=(Finset.range X).filter (fun i=>P.Coprime (u+A*i))
  let D:Finset ℕ:=B.filter (fun i=>u+A*i≤z)
  have hs:B⊆C∪D:=by
    intro i hi
    obtain ⟨hiX,hip⟩:=Finset.mem_filter.mp hi
    by_cases hle:u+A*i≤z
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hle⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hiX,?_⟩
      unfold P progressionSieveModulus
      apply Nat.Coprime.prod_left
      intro p hp
      have hpr: p.Prime:=(Finset.mem_filter.mp hp).2.1
      apply (Nat.coprime_primes hpr hip).mpr
      intro he
      have hpz:p≤z:=(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      omega
  have hD:D.card≤z:=by
    have hI:D.image (fun i=>u+A*i)⊆Finset.Icc 1 z:=by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨hiB,hiz⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hiB).2.pos,hiz⟩
    have hinj:Function.Injective (fun i:ℕ=>u+A*i):=by
      intro i j h
      change u+A*i=u+A*j at h
      exact Nat.eq_of_mul_eq_mul_left hA (by omega)
    have hh:=Finset.card_le_card hI
    rw [Finset.card_image_of_injective _ hinj] at hh
    simpa using hh
  have hb:B.card≤C.card+z:=(Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hD _))
  have hbp:(B.card:ℝ)≤(C.card:ℝ)+(z:ℝ):=by exact_mod_cast hb
  have hh:=progression_sieve_level X A u z hA hz
  change (C.card:ℝ)≤_ at hh
  exact hbp.trans (add_le_add_left hh _)

#print axioms progression_prime_count_upper
end Erdos287
