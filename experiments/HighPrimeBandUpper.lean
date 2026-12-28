import HighPrimeDyadicUpper
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Union of dyadic shells supplies a uniform reciprocal upper
bound proportional to the ratio of shell count and first exponent. -/
theorem dyadic_high_prime_band_upper (lo hi N:ℕ) (hlo:0<lo) (hN:N≤2^(lo+1))
    (hπ:∀ H≥N,(Nat.primeCounting H:ℝ)≤2*(H:ℝ)/Real.log H)
    (P:Finset ℕ) (hP:∀ p∈P,p.Prime∧2^lo<p∧p≤2^(hi+1)):
    ∑ p∈P,(1:ℝ)/p≤((hi+1-lo:ℕ):ℝ)*(8/(lo:ℝ)) := by
  let I:=Finset.Icc lo hi
  let J:=fun e=>halfPrimePool (2^(e+1))
  have hsub:P⊆I.biUnion J:=by
    intro p hp
    obtain ⟨hpr,hp1,hp2⟩:=hP p hp
    let e:=Nat.log 2 (p-1)
    have hp0:0<p-1:=by have :=hpr.two_le;omega
    have h1:2^e≤p-1:=Nat.pow_log_le_self 2 hp0.ne'
    have h2:p-1<2^(e+1):=Nat.lt_pow_succ_log_self (by decide) _
    have he1:lo≤e:=Nat.le_log_of_pow_le (by decide) (by omega)
    have he2:e≤hi:=by
      by_contra! hh
      have hpow:2^(hi+1)≤2^e:=Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_Icc.mpr ⟨he1,he2⟩,?_⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,?_⟩
    intro h
    have hh: p≤2^(e+1)/2:=(Nat.mem_primesLE.mp h).1
    rw [pow_succ,Nat.mul_div_cancel _ (by decide:0<2)] at hh
    omega
  have hnonneg:∀ p:ℕ,0≤(1:ℝ)/p:=by intro p;positivity
  have hsum: ∑ p∈P,(1:ℝ)/p≤∑ p∈I.biUnion J,(1:ℝ)/p:=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp hn=>hnonneg p)
  have hdis:(↑I:Set ℕ).PairwiseDisjoint J:=by
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hgeom:∀ k:ℕ,p∈J k→2^k<p∧p≤2^(k+1):=by
      intro k hk
      obtain ⟨h1,h2⟩:=Finset.mem_sdiff.mp hk
      have hpr:=Nat.mem_primesLE.mp h1
      refine ⟨?_,hpr.1⟩
      by_contra! hh
      exact h2 (Nat.mem_primesLE.mpr ⟨by simpa [pow_succ] using hh,hpr.2⟩)
    obtain ⟨hl,hu⟩:=hgeom e hp
    obtain ⟨hl',hu'⟩:=hgeom f hp'
    rcases lt_or_gt_of_ne hne with h|h
    · have hh:2^(e+1)≤2^f:=Nat.pow_le_pow_right (by decide) (by omega);omega
    · have hh:2^(f+1)≤2^e:=Nat.pow_le_pow_right (by decide) (by omega);omega
  rw [Finset.sum_biUnion hdis] at hsum
  refine hsum.trans ?_
  have hb:∀ e∈I,∑ p∈J e,(1:ℝ)/p≤8/(lo:ℝ):=by
    intro e he
    have hle:lo≤e:=(Finset.mem_Icc.mp he).1
    refine (dyadic_prime_reciprocal_upper N e (hlo.trans_le hle) (hN.trans (Nat.pow_le_pow_right (by decide) (by omega))) hπ).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hlo) (by exact_mod_cast hle)
  have hh:=Finset.sum_le_sum hb
  rwa [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc] at hh
#print axioms dyadic_high_prime_band_upper
end Erdos287
