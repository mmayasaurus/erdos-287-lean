import CompactPengCollisionScalePayment
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The full collision discrepancy admits an explicit upper bound in
terms of the number of prime factors of the sieve root. All of the
large factors pay the same inverse-rho bound. -/
theorem compact_collision_mass_quantitative {k W:ℕ} (P:Finset (OutsidePrime W)) (N:ℝ) (q y:ℕ)
    (hN:2≤N) (hlog:80≤Real.log N) (hq:q≠0) (hy:0<y)
    (hP:∀ p∈P,(p:ℝ)≤N) (hW:0<W) (hroot:∀ p∈q.primeFactors, y<p∧¬p∣W)
    (j:Fin k) (lam:(Fin k→ℕ)→₀ℝ)
    (hcoef:∀ d∈lam.support,|lam d|≤1)
    (hP':∀ d∈lam.support,∀ f∈lam.support,∀ a:PrimeDecoration k W,assemble a=(d,f)→a.support⊆P):
    |∑ d∈lam.support,∑ f∈lam.support,if ∃ l,l≠j∧¬q.Coprime (Nat.lcm (d l) (f l))
      then lam d*lam f*compactPrimeDensity W d f else 0|≤
      ((q.primeFactors.card:ℝ)*(k:ℝ))*((6*log N)^(3*k)*3*(k:ℝ)/(y:ℝ))/(W.totient:ℝ):=by
  classical
  let C:=((6*log N)^(3*k)*3*(k:ℝ)/(y:ℝ))/(W.totient:ℝ)
  have hC:0≤C:=by unfold C;positivity
  have hm(p:ℕ)(hp:p∈q.primeFactors)(l:Fin k):
      (∑ d∈lam.support,∑ f∈lam.support,if p∣Nat.lcm (d l) (f l)
       then |lam d*lam f*compactPrimeDensity W d f| else 0)≤C:=by
    let r:OutsidePrime W:=⟨p,Nat.prime_of_mem_primeFactors hp,(hroot p hp).2⟩
    by_cases hr:r∈P
    · have H:=compact_collision_single_prime_mass lam P r hr l hcoef hP'
      apply H.trans
      unfold C
      have hpY:(y:ℝ)≤(p:ℝ)-1:=by
        have H:(y:ℝ)+1≤p:=by exact_mod_cast (Nat.succ_le_of_lt (hroot p hp).1)
        linarith
      have hden:0<(p:ℝ)-1:=by
        have hh:(2:ℝ)≤p:=by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
      have hF:3*(k:ℝ)/((p:ℝ)-1)≤3*(k:ℝ)/(y:ℝ):=div_le_div_of_nonneg_left (by positivity) (by positivity) hpY
      have hprod:=compact_prime_abs_product_le (k:=k) (P.erase r) N hN hlog (fun x hx=>hP x (mem_erase.mp hx).2)
      have hprod0:0≤∏ x∈P.erase r,(1+3*(k:ℝ)/((x:ℝ)-1)):=by
        apply Finset.prod_nonneg
        intro x _
        have hh:(2:ℝ)≤x:=by exact_mod_cast x.property.1.two_le
        exact add_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
      apply div_le_div_of_nonneg_right _ (by positivity)
      change (3*(k:ℝ)/((p:ℝ)-1))*(∏ x∈P.erase r,(1+3*(k:ℝ)/((x:ℝ)-1)))≤_
      calc
        _≤(3*(k:ℝ)/(y:ℝ))*(6*log N)^(3*k):=mul_le_mul hF hprod hprod0 (by positivity)
        _=_:=by ring
    · have H0:∀ d∈lam.support,∀ f∈lam.support, (if p∣Nat.lcm (d l) (f l)
        then |lam d*lam f*compactPrimeDensity W d f| else 0)=0:=by
        intro d hd f hf
        by_cases H:compactTupleAllowed W (d,f)
        · obtain ⟨a,ha⟩:=compact_assemble_surjective _ H
          have hn:¬p∣Nat.lcm (d l) (f l):=by
            intro hp'
            have hh:(p:ℕ)∣(assemble a).1 l∨(p:ℕ)∣(assemble a).2 l:=by rw [ha];exact (prime_dvd_lcm_iff r.property.1).mp hp'
            change (r:ℕ)∣(assemble a).1 l∨(r:ℕ)∣(assemble a).2 l at hh
            rw [prime_dvd_assemble_left,prime_dvd_assemble_right] at hh
            have hs:r∈a.support:=by
              apply Finsupp.mem_support_iff.mpr
              intro H0
              simp [H0,show (0:PrimeState k)=PrimeState.absent by rfl] at hh
            exact hr (hP' d hd f hf a ha hs)
          simp [hn]
        · simp [compactPrimeDensity,H]
      have hz:(∑ d∈lam.support,∑ f∈lam.support,if p∣Nat.lcm (d l) (f l)
        then |lam d*lam f*compactPrimeDensity W d f| else 0)=0:=by
        apply Finset.sum_eq_zero
        intro d hd
        exact Finset.sum_eq_zero (fun f hf=>H0 d hd f hf)
      rw [hz];exact hC
  apply (compact_collision_mass_bound q W hq j lam).trans
  have H:(∑ d∈lam.support,∑ f∈lam.support,∑ p∈q.primeFactors,∑ l:Fin k,
        if l≠j∧p∣Nat.lcm (d l) (f l) then |lam d*lam f*compactPrimeDensity W d f| else 0)≤
      ∑ p∈q.primeFactors,∑ l:Fin k,∑ d∈lam.support,∑ f∈lam.support,
        if p∣Nat.lcm (d l) (f l) then |lam d*lam f*compactPrimeDensity W d f| else 0:=by
    have h: (∑ d∈lam.support,∑ f∈lam.support,∑ p∈q.primeFactors,∑ l:Fin k,
        if l≠j∧p∣Nat.lcm (d l) (f l) then |lam d*lam f*compactPrimeDensity W d f| else 0)≤
       ∑ d∈lam.support,∑ f∈lam.support,∑ p∈q.primeFactors,∑ l:Fin k,
        if p∣Nat.lcm (d l) (f l) then |lam d*lam f*compactPrimeDensity W d f| else 0:=by
      apply sum_le_sum;intro d _
      apply sum_le_sum;intro f _
      apply sum_le_sum;intro p _
      apply sum_le_sum;intro l _
      split_ifs <;> simp_all [abs_nonneg]
    apply h.trans_eq
    simp_rw [sum_comm (s:=lam.support) (t:=q.primeFactors)]
    apply sum_congr rfl
    intro p _
    simp_rw [sum_comm (s:=lam.support) (t:=(univ:Finset (Fin k)))]
  apply H.trans
  calc
    _≤∑ p∈q.primeFactors,∑ l:Fin k,C:=by
      apply sum_le_sum
      intro p hp
      exact sum_le_sum (fun l _=>hm p hp l)
    _=_:=by simp [C];ring
#print axioms compact_collision_mass_quantitative
end
end Erdos287.CompactPole
