import SelbergProgression
open scoped BigOperators
namespace Erdos287

/-- Odd square divisors have a summable reciprocal-square budget.
The comparison is telescoping and does not rely on prime estimates. -/
theorem odd_square_reciprocal_budget (K:ℕ):
    (∑ k∈Finset.range K,(1:ℝ)/((2*(k+1)+1:ℕ):ℝ)^2) ≤
      (1:ℝ)/4-1/(4*(K+1:ℕ):ℝ) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have h1:(0:ℝ)<(K:ℝ)+1:=by positivity
    have h2:(0:ℝ)<(K:ℝ)+2:=by positivity
    have h3:(0:ℝ)<2*((K:ℝ)+1)+1:=by positivity
    have hle:(1:ℝ)/(2*((K:ℝ)+1)+1)^2≤1/(4*((K:ℝ)+1))-1/(4*((K:ℝ)+2)):=by
      field_simp
      nlinarith
    push_cast at ih ⊢
    norm_num at ih hle ⊢
    rw [show (K:ℝ)+1+1=(K:ℝ)+2 by ring]
    linarith

/-- Among indices in a consecutive odd progression, a divisor m
coprime to 2 excludes at most H/m+1 sites. -/
theorem odd_progression_divisor_count (H u m:ℕ) (hm:0<m) (hc:Nat.Coprime 2 m):
    (((Finset.range H).filter (fun i=>m∣u+2*i)).card:ℝ)≤(H:ℝ)/m+1 := by
  have hr:=sieve_coprime_progression_error H m 2 u hm (by decide) hc
  have hq:(((Finset.range H).filter (fun i=>m∣u+2*i)).card:ℚ)≤(H:ℚ)/m+1:=by
    have h:= (abs_lt.mp hr).2
    linarith
  have hcast:(((((Finset.range H).filter (fun i=>m∣u+2*i)).card:ℚ):ℝ))≤(((H:ℚ)/m+1:ℚ):ℝ):=(Rat.cast_le).mpr hq
  simpa only [Rat.cast_natCast,Rat.cast_add,Rat.cast_div,Rat.cast_one] using hcast

/-- Every non-squarefree odd positive value has a square divisor
from the short list of odd squares below the upper endpoint. -/
theorem odd_square_divisor_index (n M:ℕ) (hn:0<n) (hM:n≤M)
    (ho:Odd n) (hs:¬Squarefree n) :
    ∃ k∈Finset.range M.sqrt,(2*(k+1)+1)^2∣n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hpd⟩:=hs
  have hpo:Odd p:=by
    rcases hp.eq_two_or_odd with he|he
    · subst p
      exfalso
      exact ho.not_two_dvd_nat (dvd_trans (by decide:2∣2*2) hpd)
    · exact Nat.odd_iff.mpr he
  obtain ⟨k,hk⟩:=hpo
  have h1:1≤k:=by have :=hp.two_le;omega
  refine ⟨k-1,Finset.mem_range.mpr ?_,?_⟩
  · have hp2:p*p≤M:=(Nat.le_of_dvd hn hpd).trans hM
    have ht:p≤M.sqrt:=Nat.le_sqrt.mpr hp2
    omega
  · have he:2*((k-1)+1)+1=p:=by omega
    rw [he,pow_two]
    exact hpd

#print axioms odd_square_reciprocal_budget
#print axioms odd_progression_divisor_count
#print axioms odd_square_divisor_index
end Erdos287

namespace Erdos287
/-- With an odd starting point, at most a quarter of the progression
plus a square-root error can be lost to all proper square divisors. -/
theorem odd_squarefree_loss (H u M:ℕ) (hu:Odd u)
    (hu0:0<u) (hM:∀ i<H,u+2*i≤M):
    (((Finset.range H).filter (fun i=>¬Squarefree (u+2*i))).card:ℝ)≤(H:ℝ)/4+M.sqrt:=by
  classical
  let B:Finset ℕ:=(Finset.range H).filter (fun i=>¬Squarefree (u+2*i))
  let F:ℕ→Finset ℕ:=fun k=>(Finset.range H).filter (fun i=>(2*(k+1)+1)^2∣u+2*i)
  have hsub:B⊆(Finset.range M.sqrt).biUnion F:=by
    intro i hi
    obtain ⟨hi,hs⟩:=Finset.mem_filter.mp hi
    obtain ⟨k,hk,hdiv⟩:=odd_square_divisor_index (u+2*i) M (by omega) (hM i (Finset.mem_range.mp hi))
      (by obtain ⟨v,hv⟩:=hu;exact ⟨v+i,by omega⟩) hs
    exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hi,hdiv⟩⟩
  have hh:B.card≤∑ k∈Finset.range M.sqrt,(F k).card:=(Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal:(B.card:ℝ)≤∑ k∈Finset.range M.sqrt,((F k).card:ℝ):=by exact_mod_cast hh
  calc
    _≤∑ k∈Finset.range M.sqrt,((F k).card:ℝ):=hreal
    _≤∑ k∈Finset.range M.sqrt,((H:ℝ)/((2*(k+1)+1:ℕ):ℝ)^2+1):=by
      apply Finset.sum_le_sum
      intro k hk
      have hm:0<(2*(k+1)+1)^2:=by positivity
      have hc:Nat.Coprime 2 ((2*(k+1)+1)^2):=by
        apply Nat.Coprime.pow_right
        apply Nat.prime_two.coprime_iff_not_dvd.mpr
        omega
      have hh:=odd_progression_divisor_count H u _ hm hc
      push_cast at hh
      simpa [F] using hh
    _≤_:=by
      simp_rw [div_eq_mul_inv,←one_div]
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      have hs:=odd_square_reciprocal_budget M.sqrt
      have hle:∑ k∈Finset.range M.sqrt, (1:ℝ)/((2*(k+1)+1:ℕ):ℝ)^2≤1/4:=by
        exact hs.trans (sub_le_self _ (by positivity))
      have hp:=mul_le_mul_of_nonneg_left hle (show (0:ℝ)≤H by positivity)
      linarith

/-- Two additional odd prime divisors can remove at most one third
and one fifth of the odd progression, respectively. Enough density
remains after excluding every square. -/
theorem odd_squarefree_two_prime_density (H u M p q:ℕ)
    (hu:Odd u) (hu0:0<u) (hM:∀ i<H,u+2*i≤M)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q):
    ((13:ℝ)/60)*H≤
      (((Finset.range H).filter (fun i=>Squarefree (u+2*i)∧¬p∣u+2*i∧¬q∣u+2*i)).card:ℝ)+M.sqrt+2 := by
  classical
  let A:=Finset.range H
  let B:=A.filter (fun i=>¬Squarefree (u+2*i))
  let C:=A.filter (fun i=>p∣u+2*i)
  let D:=A.filter (fun i=>q∣u+2*i)
  let G:=A.filter (fun i=>Squarefree (u+2*i)∧¬p∣u+2*i∧¬q∣u+2*i)
  have hsub:A⊆G∪(B∪(C∪D)):=by
    intro i hi
    by_cases hs:Squarefree (u+2*i)
    · by_cases hpd:p∣u+2*i
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hpd⟩)))
      · by_cases hqd:q∣u+2*i
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hqd⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hs,hpd,hqd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hs⟩))
  have hcard:A.card≤G.card+B.card+C.card+D.card:=by
    have h1:= (Finset.card_le_card hsub).trans (Finset.card_union_le G (B∪(C∪D)))
    have h2:=Finset.card_union_le B (C∪D)
    have h3:=Finset.card_union_le C D
    omega
  have hreal:(H:ℝ)≤(G.card:ℝ)+B.card+C.card+D.card:=by
    have hh:H≤G.card+B.card+C.card+D.card:=by simpa [A] using hcard
    exact_mod_cast hh
  have hb:=odd_squarefree_loss H u M hu hu0 hM
  change (B.card:ℝ)≤_ at hb
  have hc:Nat.Coprime 2 p:=(Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hd:Nat.Coprime 2 q:=(Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have hC:=odd_progression_divisor_count H u p hp.pos hc
  have hD:=odd_progression_divisor_count H u q hq.pos hd
  change (C.card:ℝ)≤_ at hC
  change (D.card:ℝ)≤_ at hD
  have hpc:(H:ℝ)/p≤(H:ℝ)/3:=div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hp3)
  have hqc:(H:ℝ)/q≤(H:ℝ)/5:=div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hq5)
  change (13:ℝ)/60*H≤(G.card:ℝ)+M.sqrt+2
  linarith

#print axioms odd_squarefree_loss
#print axioms odd_squarefree_two_prime_density
end Erdos287

namespace Erdos287
/-- Uniform positive density in a dyadic shell of odd squarefree
numbers, even when the two excluded odd primes depend on the shell. -/
theorem dyadic_squarefree_two_prime (j p q:ℕ) (hj:16≤j)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q):
    2^j≤20*((Finset.Ioc (2^j) (2^(j+1))).filter
      (fun d=>Odd d ∧ Squarefree d ∧ ¬p∣d ∧ ¬q∣d)).card := by
  classical
  let H:ℕ:=2^(j-1)
  let u:ℕ:=2^j+1
  let M:ℕ:=2^(j+1)
  have hj0:0<j:=by omega
  have hH:2*H=2^j:=by
    dsimp [H]
    rw [←pow_succ']
    congr 1
    omega
  have hM:M=2*2^j:=by dsimp [M];rw [pow_succ']
  have hu:Odd u:=by
    dsimp [u]
    refine ⟨H,?_⟩
    rw [←hH]
  have hd:=odd_squarefree_two_prime_density H u M p q hu (by dsimp [u];omega) (fun i hi=>by dsimp [u];omega) hp hq hp3 hq5
  let G:Finset ℕ:=(Finset.range H).filter (fun i=>Squarefree (u+2*i)∧¬p∣u+2*i∧¬q∣u+2*i)
  let S:Finset ℕ:=(Finset.Ioc (2^j) (2^(j+1))).filter (fun d=>Odd d∧Squarefree d∧¬p∣d∧¬q∣d)
  have hsub:G.image (fun i=>u+2*i)⊆S:=by
    intro d hd
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨hi,hs,hp,hq⟩:=Finset.mem_filter.mp hi
    have hi':i<H:=Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,?_,hs,hp,hq⟩
    · dsimp [u];omega
    · change u+2*i≤M
      dsimp [u];omega
    · obtain ⟨v,hv⟩:=hu
      exact ⟨v+i,by omega⟩
  have hinj:Function.Injective (fun i:ℕ=>u+2*i):=by intro i k h; change u+2*i=u+2*k at h; omega
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hcard
  have hlow:32768≤H:=by
    dsimp [H]
    exact (show 32768=2^15 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hsqr:(M.sqrt)^2≤M:=by simpa [pow_two] using Nat.sqrt_le' M
  have herror: 60*(M.sqrt+2)≤7*H:=by
    have hm:M=4*H:=by omega
    by_contra! hn
    have hx:M.sqrt*60>7*H-120:=by omega
    have hbig:H≥32768:=hlow
    have hs:(60*M.sqrt)^2≤3600*M:=by rw [mul_pow]; exact Nat.mul_le_mul_left _ hsqr
    have h1:6*H<60*M.sqrt:=by omega
    have h2: (6*H)^2<(60*M.sqrt)^2:=Nat.pow_lt_pow_left h1 (by decide)
    have hss:(60*M.sqrt)^2≤3600*(4*H):=hs.trans_eq (congrArg (fun n:ℕ=>3600*n) hm)
    clear hs
    have hlow2:14400*H≤36*H*H:=by
      have he:14400≤36*H:=by omega
      exact Nat.mul_le_mul_right H he
    have h2':(6*H)^2=36*H*H:=by ring
    have hcontr:=h2.trans_le hss
    rw [h2'] at hcontr
    have hs':3600*(4*H)=14400*H:=by ring
    rw [hs'] at hcontr
    exact (not_lt_of_ge hlow2) hcontr
  change (13:ℝ)/60*H≤(G.card:ℝ)+M.sqrt+2 at hd
  have he:(60:ℝ)*((M.sqrt:ℝ)+2)≤7*(H:ℝ):=by exact_mod_cast herror
  have hc:(G.card:ℝ)≤S.card:=by exact_mod_cast hcard
  have hneed:(H:ℝ)≤10*(S.card:ℝ):=by linarith
  have hn:H≤10*S.card:=by exact_mod_cast hneed
  change 2^j≤20*S.card
  omega

#print axioms dyadic_squarefree_two_prime
end Erdos287

namespace Erdos287
/-- The explicit squarefree shell count supplies a uniform harmonic
mass, and reciprocal totients are at least as large as reciprocals. -/
theorem dyadic_squarefree_totient_mass (j p q:ℕ) (hj:16≤j)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q):
    (1:ℝ)/40≤∑ d∈(Finset.Ioc (2^j) (2^(j+1))).filter
      (fun d=>Odd d∧Squarefree d∧¬p∣d∧¬q∣d),(d.totient:ℝ)⁻¹ := by
  classical
  let S:Finset ℕ:=(Finset.Ioc (2^j) (2^(j+1))).filter (fun d=>Odd d∧Squarefree d∧¬p∣d∧¬q∣d)
  have hc:=dyadic_squarefree_two_prime j p q hj hp hq hp3 hq5
  change 2^j≤20*S.card at hc
  have hcr:((2:ℕ)^j:ℝ)≤20*(S.card:ℝ):=by exact_mod_cast hc
  have hpow:((2:ℕ)^(j+1):ℝ)=2*((2:ℕ)^j:ℝ):=by simp [pow_succ,mul_comm]
  have hpos:0<((2:ℕ)^(j+1):ℝ):=by positivity
  calc
    (1:ℝ)/40≤(S.card:ℝ)/((2:ℕ)^(j+1):ℝ):=by
      apply (le_div_iff₀ hpos).mpr
      rw [hpow]
      push_cast at hcr ⊢
      linarith
    _=∑ d∈S,(1:ℝ)/((2:ℕ)^(j+1):ℝ):=by simp [div_eq_mul_inv]
    _≤_:=by
      apply Finset.sum_le_sum
      intro d hd
      have hmem:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hd).1
      have hd0:0<d:=by omega
      have hφ:0<d.totient:=Nat.totient_pos.mpr hd0
      rw [←one_div]
      exact one_div_le_one_div_of_le (by exact_mod_cast hφ)
        (by exact_mod_cast (Nat.totient_le d).trans hmem.2)

/-- Disjoint dyadic shells combine to give a lower bound proportional
to the number of dyadic scales, uniformly in the excluded primes. -/
theorem squarefree_totient_log_budget (z p q n:ℕ) (hz:2^(16+n)≤z)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (A:ℕ) (hA:∀ d, Odd d→¬p∣d→¬q∣d→A.Coprime d):
    (n:ℝ)/40≤∑ d∈(Finset.Icc 1 z).filter
      (fun d=>Squarefree d∧A.Coprime d),(d.totient:ℝ)⁻¹ := by
  classical
  let S:ℕ→Finset ℕ:=fun j=>(Finset.Ioc (2^(16+j)) (2^(16+j+1))).filter
      (fun d=>Odd d∧Squarefree d∧¬p∣d∧¬q∣d)
  let T:Finset ℕ:=(Finset.Icc 1 z).filter (fun d=>Squarefree d∧A.Coprime d)
  have hsub:(Finset.range n).biUnion S⊆T:=by
    intro d hd
    obtain ⟨j,hj,hd⟩:=Finset.mem_biUnion.mp hd
    obtain ⟨hjD,ho,hs,hp,hq⟩:=Finset.mem_filter.mp hd
    obtain ⟨hlo,hhi⟩:=Finset.mem_Ioc.mp hjD
    have hj':j<n:=Finset.mem_range.mp hj
    have hle:2^(16+j+1)≤z:=(Nat.pow_le_pow_right (by decide) (show 16+j+1≤16+n by omega)).trans hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hhi.trans hle⟩,hs,hA d ho hp hq⟩
  have hdis:(↑(Finset.range n):Set ℕ).PairwiseDisjoint S:=by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro d hdi hdj
    obtain ⟨hilo,hihi⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hdi).1
    obtain ⟨hjlo,hjhi⟩:=Finset.mem_Ioc.mp (Finset.mem_filter.mp hdj).1
    rcases lt_or_gt_of_ne hij with h|h
    · have hh:2^(16+i+1)≤2^(16+j):=Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hh:2^(16+j+1)≤2^(16+i):=Nat.pow_le_pow_right (by decide) (by omega)
      omega
  calc
    _=∑ j∈Finset.range n,(1:ℝ)/40:=by simp [div_eq_mul_inv]
    _≤∑ j∈Finset.range n,∑ d∈S j,(d.totient:ℝ)⁻¹:=by
      apply Finset.sum_le_sum
      intro j hj
      exact dyadic_squarefree_totient_mass (16+j) p q (by omega) hp hq hp3 hq5
    _=∑ d∈(Finset.range n).biUnion S,(d.totient:ℝ)⁻¹:=(Finset.sum_biUnion hdis).symm
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)

#print axioms dyadic_squarefree_totient_mass
#print axioms squarefree_totient_log_budget
end Erdos287

namespace Erdos287
/-- Specialize the logarithmic lower bound to the actual contact
slope, a prime power times one additional prime (plus parity). -/
theorem contact_slope_coprime (p q e:ℕ) (hp:p.Prime) (hq:q.Prime)
    (_hpo:Odd p) (_hqo:Odd q) :
    ∀ d,Odd d→¬p∣d→¬q∣d→(2*p^e*q).Coprime d:=by
  intro d hd hp' hq'
  have h2:Nat.Coprime 2 d:=Nat.prime_two.coprime_iff_not_dvd.mpr hd.not_two_dvd_nat
  have h1:Nat.Coprime p d:=hp.coprime_iff_not_dvd.mpr hp'
  have h3:Nat.Coprime q d:=hq.coprime_iff_not_dvd.mpr hq'
  exact (h2.mul_left (h1.pow_left e)).mul_left h3

theorem contact_prime_progression_sieve (X u A z n p q:ℕ)
    (hA:0<A) (hn:0<n) (hz:2^(16+n)≤z)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (hc:∀ d,Odd d→¬p∣d→¬q∣d→A.Coprime d) :
    (((Finset.range X).filter (fun i=>(u+A*i).Prime)).card:ℝ)≤
      40*(X:ℝ)/n+(z:ℝ)^4+z:=by
  have hz0:0<z:=(pow_pos (by decide:0<2) _).trans_le hz
  have hupper:=progression_prime_count_upper X A u z hA hz0
  have hlower:=squarefree_totient_log_budget z p q n hz hp hq hp3 hq5 A hc
  apply hupper.trans
  apply add_le_add_left
  apply add_le_add_left
  have hh:0<(n:ℝ)/40:=by positivity
  have hdiv:=div_le_div_of_nonneg_left (show (0:ℝ)≤X by positivity) hh hlower
  calc
    _≤(X:ℝ)/((n:ℝ)/40):=hdiv
    _=40*(X:ℝ)/n:=by ring

#print axioms contact_slope_coprime
#print axioms contact_prime_progression_sieve
end Erdos287

namespace Erdos287
/-- At a dyadic progression length the sieve level may grow as an
eighth power of the length, giving an explicit logarithmic saving. -/
theorem contact_prime_progression_dyadic (X u A k p q:ℕ)
    (hA:0<A) (hk:32≤k) (hX:2^(8*k)≤X)
    (hp:p.Prime) (hq:q.Prime) (hp3:3≤p) (hq5:5≤q)
    (hc:∀ d,Odd d→¬p∣d→¬q∣d→A.Coprime d) :
    (((Finset.range X).filter (fun i=>(u+A*i).Prime)).card:ℝ)≤
      81*(X:ℝ)/k:=by
  have hh:=contact_prime_progression_sieve X u A (2^k) (k-16) p q hA
    (by omega) (by rw [show 16+(k-16)=k by omega]) hp hq hp3 hq5 hc
  have hk0:0<(k:ℝ):=by positivity
  have hkn:0<((k-16:ℕ):ℝ):=by exact_mod_cast (show 0<k-16 by omega)
  have hk2:(k:ℝ)≤2*((k-16:ℕ):ℝ):=by
    have hhh:k≤2*(k-16):=by omega
    exact_mod_cast hhh
  have hmain:40*(X:ℝ)/(k-16:ℕ)≤80*(X:ℝ)/k:=by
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
  linarith [show 81*(X:ℝ)/k=80*(X:ℝ)/k+(X:ℝ)/k by ring]

#print axioms contact_prime_progression_dyadic
end Erdos287
