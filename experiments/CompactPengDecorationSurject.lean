import CompactPengMarkedFiniteSum
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactTupleAllowed {k:ℕ} (W:ℕ) (d: (Fin k→ℕ)×(Fin k→ℕ)):Prop:=
    (∀ i,Squarefree (d.1 i) ∧ Squarefree (d.2 i)) ∧
    (∀ i,(d.1 i).Coprime W ∧ (d.2 i).Coprime W) ∧
    Pairwise (fun i j:Fin k=>(Nat.lcm (d.1 i) (d.2 i)).Coprime (Nat.lcm (d.1 j) (d.2 j)))

theorem compact_assemble_allowed {k W:ℕ} (a:PrimeDecoration k W):
    compactTupleAllowed W (assemble a):=by
  exact ⟨fun i=>⟨(assemble_squarefree a).1 i,(assemble_squarefree a).2 i⟩,
    fun i=>⟨product_primes_coprime (leftPrimes a i),product_primes_coprime (rightPrimes a i)⟩,assemble_pairwise_coprime a⟩

/-- Every permitted pair of divisor tuples is assembled by one prime
decoration: distinct coordinates never compete for the same prime. -/
theorem compact_assemble_surjective {k W:ℕ} (d:(Fin k→ℕ)×(Fin k→ℕ))
    (hd:compactTupleAllowed W d) : ∃ a:PrimeDecoration k W,assemble a=d:=by
  classical
  let q:Fin k→ℕ:=fun i=>Nat.lcm (d.1 i) (d.2 i)
  have hq (i:Fin k):q i≠0:=Nat.lcm_ne_zero ((hd.1 i).1.ne_zero) ((hd.1 i).2.ne_zero)
  let active:OutsidePrime W→Prop:=fun p=>∃ i,(p:ℕ)∣q i
  let idx:(p:OutsidePrime W)→ active p→Fin k:=fun p hp=>Classical.choose hp
  have hi(p:OutsidePrime W)(hp:active p):(p:ℕ)∣q (idx p hp):=Classical.choose_spec hp
  have hu(p:OutsidePrime W)(hp:active p)(i:Fin k)(hpi:(p:ℕ)∣q i):i=idx p hp:=by
    by_contra hn
    have h:=hd.2.2 hn
    exact p.property.1.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpi (hi p hp))
  let v:OutsidePrime W→PrimeState k:=fun p=>
    if hp:active p then
      if (p:ℕ)∣d.1 (idx p hp) then
        if (p:ℕ)∣d.2 (idx p hp) then PrimeState.both (idx p hp) else PrimeState.left (idx p hp)
      else PrimeState.right (idx p hp)
    else 0
  have hv:(Function.support v).Finite:=by
    let B:Finset ℕ:=Finset.univ.biUnion (fun i=> (q i).primeFactors)
    apply (B.finite_toSet.preimage Subtype.val_injective.injOn).subset
    intro p hp
    have hact:active p:=by
      by_contra h; exact hp (by simp [v,h])
    obtain ⟨i,hi⟩:=hact
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(Nat.mem_primeFactors_of_ne_zero (hq i)).mpr ⟨p.property.1,hi⟩⟩
  let a:PrimeDecoration k W:=Finsupp.ofSupportFinite v hv
  have hvL(p:OutsidePrime W)(i:Fin k):
      (v p=PrimeState.left i∨v p=PrimeState.both i)↔(p:ℕ)∣d.1 i:=by
    by_cases ha:active p
    · have hidx:=hi p ha
      have hqr: (p:ℕ)∣d.1 (idx p ha) ∨ (p:ℕ)∣d.2 (idx p ha):=
        (prime_dvd_lcm_iff p.property.1).mp hidx
      have hforce: (p:ℕ)∣d.1 i→i=idx p ha:=fun h=>hu p ha i (h.trans (Nat.dvd_lcm_left _ _))
      unfold v
      rw [dif_pos ha]
      split_ifs <;> simp_all
      all_goals first | exact ⟨fun h=>by subst i; assumption,fun h=>(hforce h).symm⟩ | exact fun h=>by rw [hforce h] at h; contradiction
    · have hneg:¬(p:ℕ)∣d.1 i:=fun h=>ha ⟨i,h.trans (Nat.dvd_lcm_left _ _)⟩
      simp [v,ha,hneg,show (0:PrimeState k)=PrimeState.absent by rfl]
  have hvR(p:OutsidePrime W)(i:Fin k):
      (v p=PrimeState.right i∨v p=PrimeState.both i)↔(p:ℕ)∣d.2 i:=by
    by_cases ha:active p
    · have hidx:=hi p ha
      have hqr: (p:ℕ)∣d.1 (idx p ha) ∨ (p:ℕ)∣d.2 (idx p ha):=
        (prime_dvd_lcm_iff p.property.1).mp hidx
      have hforce: (p:ℕ)∣d.2 i→i=idx p ha:=fun h=>hu p ha i (h.trans (Nat.dvd_lcm_right _ _))
      unfold v
      rw [dif_pos ha]
      split_ifs <;> simp_all
      all_goals first | exact ⟨fun h=>by subst i; assumption,fun h=>(hforce h).symm⟩ | exact fun h=>by rw [hforce h] at h; contradiction
    · have hneg:¬(p:ℕ)∣d.2 i:=fun h=>ha ⟨i,h.trans (Nat.dvd_lcm_right _ _)⟩
      simp [v,ha,hneg,show (0:PrimeState k)=PrimeState.absent by rfl]
  refine ⟨a,Prod.ext (funext fun i=>?_) (funext fun i=>?_)⟩
  · apply squarefree_eq_of_prime_divisors ((assemble_squarefree a).1 i) (hd.1 i).1
    intro p hp
    by_cases hpW:p∣W
    · have hl:¬p∣(assemble a).1 i:=fun h=>hp.not_dvd_one ((product_primes_coprime (leftPrimes a i)).gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      have hr:¬p∣d.1 i:=fun h=>hp.not_dvd_one ((hd.2.1 i).1.gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      simp [hl,hr]
    · let r:OutsidePrime W:=⟨p,hp,hpW⟩
      change (r:ℕ)∣(assemble a).1 i ↔ (r:ℕ)∣d.1 i
      rw [prime_dvd_assemble_left]
      exact hvL r i
  · apply squarefree_eq_of_prime_divisors ((assemble_squarefree a).2 i) (hd.1 i).2
    intro p hp
    by_cases hpW:p∣W
    · have hl:¬p∣(assemble a).2 i:=fun h=>hp.not_dvd_one ((product_primes_coprime (rightPrimes a i)).gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      have hr:¬p∣d.2 i:=fun h=>hp.not_dvd_one ((hd.2.1 i).2.gcd_eq_one ▸ Nat.dvd_gcd h hpW)
      simp [hl,hr]
    · let r:OutsidePrime W:=⟨p,hp,hpW⟩
      change (r:ℕ)∣(assemble a).2 i ↔ (r:ℕ)∣d.2 i
      rw [prime_dvd_assemble_right]
      exact hvR r i
#print axioms compact_assemble_allowed
#print axioms compact_assemble_surjective
end
end Erdos287.CompactPole
