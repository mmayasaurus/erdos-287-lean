import CompactPengNormalizationRatio
import CompactPengMertensNormalize

namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000

def compactSieveIntervalProduct (y Q:ℕ):ℝ :=
  ∏ p ∈ (Ioc y Q).filter Nat.Prime, (1-1/(p:ℝ))

/-- The pre-sieve correction cancels exactly, not asymptotically. -/
theorem compact_two_stage_product (U D y Q:ℕ) (hyQ:y≤Q)
    (hW:∀ p∈(preSieveModulus U D).primeFactors,p≤y):
    compactFrozenReal U D * preSievedPrimeProduct y (preSieveModulus U D) *
      compactSieveIntervalProduct y Q = primeProduct Q := by
  let P := (Ioc 0 y).filter Nat.Prime
  let W := (preSieveModulus U D).primeFactors
  let T := (Ioc y Q).filter Nat.Prime
  have hWP : W ⊆ P := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hprime.pos,hW p hp⟩,hprime⟩
  have hdisj : Disjoint W (P \ W) := Finset.disjoint_sdiff
  have hsplit : W ∪ (P \ W) = P := by
    ext p
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (hp|hp)
      · exact hWP hp
      · exact hp.1
    · intro hp
      by_cases hw:p∈W
      · exact Or.inl hw
      · exact Or.inr ⟨hp,hw⟩
  have hdisj2 : Disjoint P T := by
    apply Finset.disjoint_left.mpr
    intro p hp ht
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp ht).1).1
  have hsplit2 : P ∪ T = (Ioc 0 Q).filter Nat.Prime := by
    ext p
    simp only [P,T,mem_union,mem_filter,mem_Ioc]
    constructor
    · rintro (hp|hp)
      · exact ⟨⟨hp.1.1,hp.1.2.trans hyQ⟩,hp.2⟩
      · exact ⟨⟨lt_of_le_of_lt (Nat.zero_le y) hp.1.1,hp.1.2⟩,hp.2⟩
    · intro hp
      by_cases hpy:p≤y
      · exact Or.inl ⟨⟨hp.1.1,hpy⟩,hp.2⟩
      · exact Or.inr ⟨⟨Nat.lt_of_not_ge hpy,hp.1.2⟩,hp.2⟩
  unfold compactFrozenReal preSievedPrimeProduct compactSieveIntervalProduct primeProduct
  rw [←compact_presieve_factors,Nat.floor_natCast]
  change (∏ p ∈ W, (1-1/(p:ℝ))) * (∏ p ∈ P \ W, (1-1/(p:ℝ))) *
    (∏ p ∈ T, (1-1/(p:ℝ))) = _
  rw [←Finset.prod_union hdisj,hsplit,←Finset.prod_union hdisj2,hsplit2]

/-- Actual pair-sieve survival factors have denominator p-1, not p.
Their product is at most the ordinary prime product. -/
def compactPairSurvivalProduct (y Q:ℕ):ℝ :=
  ∏ p ∈ (Ioc y Q).filter Nat.Prime, (1-1/((p:ℝ)-1))

theorem compact_pair_survival_le (y Q:ℕ):
    0≤compactPairSurvivalProduct y Q ∧
    compactPairSurvivalProduct y Q≤compactSieveIntervalProduct y Q := by
  have hp(p:ℕ)(h:p∈(Ioc y Q).filter Nat.Prime):(2:ℝ)≤p:=by
    exact_mod_cast (mem_filter.mp h).2.two_le
  have hn(p:ℕ)(h:p∈(Ioc y Q).filter Nat.Prime):0≤1-1/((p:ℝ)-1):=by
    have h2:=hp p h
    exact sub_nonneg.mpr ((div_le_one (by linarith:0<(p:ℝ)-1)).mpr (by linarith))
  unfold compactPairSurvivalProduct compactSieveIntervalProduct
  refine ⟨prod_nonneg hn,prod_le_prod₀ hn (fun p h=>?_ )⟩
  have h2:=hp p h
  have hi:1/(p:ℝ)≤1/((p:ℝ)-1):=div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

theorem compact_interval_product_nonneg (y Q:ℕ):
    0≤compactSieveIntervalProduct y Q := by
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ)≤p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
  exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<p)).mpr (by linarith))

/-- Peng's two-stage survival normalization, with the cutoff conditions explicit. -/
theorem compact_normalized_survival_bound (U D y Q:ℕ) (N:ℝ) (hyQ:y≤Q)
    (hW:∀ p∈(preSieveModulus U D).primeFactors,p≤y)
    (hQ:2≤Q) (hQlog:10^12≤log (Q:ℝ)) (hNlog:log N/4-1≤log (Q:ℝ)):
    (compactFrozenReal U D*log N)*preSievedPrimeProduct y (preSieveModulus U D)*
      compactSieveIntervalProduct y Q ≤ 4*exp (-eulerMascheroniConstant)*(1+1/1000000:ℝ) := by
  have hs:=compact_two_stage_product U D y Q hyQ hW
  have hQ' : (2:ℝ)≤Q := by exact_mod_cast hQ
  have hprod:=primeProduct_pos (show (1:ℝ)<Q by linarith)
  have hm:exp eulerMascheroniConstant*log (Q:ℝ)*primeProduct Q≤1+1/10000000 := by
    have he:40/log (Q:ℝ)≤1/10000000 := (div_le_iff₀ (by linarith : 0<log (Q:ℝ))).mpr (by linarith)
    linarith [(abs_le.mp (normalized_primeProduct_error hQ' (by linarith))).2]
  have hc:exp (-eulerMascheroniConstant)*(exp eulerMascheroniConstant*log (Q:ℝ)*primeProduct Q)=log (Q:ℝ)*primeProduct Q := by
    rw [exp_neg]
    field_simp
  have hm' := mul_le_mul_of_nonneg_left hm (exp_pos (-eulerMascheroniConstant)).le
  rw [hc] at hm'
  have hn:log N≤4*(1+1/10000000)*log (Q:ℝ):=by nlinarith only [hNlog,hQlog]
  have hrewrite:(compactFrozenReal U D*log N)*preSievedPrimeProduct y (preSieveModulus U D)*
      compactSieveIntervalProduct y Q=log N*primeProduct Q:=by rw [←hs];ring
  rw [hrewrite]
  calc
    _ ≤ (4*(1+1/10000000)*log (Q:ℝ))*primeProduct Q:=mul_le_mul_of_nonneg_right hn hprod.le
    _ = 4*(1+1/10000000)*(log (Q:ℝ)*primeProduct Q):=by ring
    _ ≤ 4*(1+1/10000000)*(exp (-eulerMascheroniConstant)*(1+1/10000000)):=mul_le_mul_of_nonneg_left hm' (by norm_num)
    _ ≤ _ := by nlinarith [exp_pos (-eulerMascheroniConstant)]

#print axioms compact_two_stage_product
#print axioms compact_pair_survival_le
#print axioms compact_normalized_survival_bound
end
end Erdos287.CompactPole
