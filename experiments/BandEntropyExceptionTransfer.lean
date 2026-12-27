import StrictBandEntropy
import TerminalIntervalExceptions
open scoped BigOperators
namespace Erdos287

/-- Transfer the positive proportional deficit to a multiplicative
bound on the actual number of admissible distinct subset values. -/
theorem uniform_band_value_bound (α0:ℝ) (ha:0<α0) :
    ∃ δ:ℝ,0<δ ∧ δ<1 ∧ ∃ N:ℕ,∀ n≥N,∀ α≥α0,
      ((subsetValues (strictBand α n) (fun i=>(1:ℚ)/i)).card:ℝ)≤
        ((subsetValues (Finset.Icc 1 n) (fun i=>(1:ℚ)/i)).card:ℝ)^(1-δ) := by
  obtain ⟨δ,hδ,hδ1,N,hN⟩:=uniform_strict_band_entropy α0 ha
  refine ⟨δ,hδ,hδ1,N,?_⟩
  intro n hn α hα
  have h:=hN n hn α hα
  unfold fullEntropy poolEntropy at h
  have hA:(0:ℝ)<(subsetValues (strictBand α n) (fun i=>(1:ℚ)/i)).card:=by
    exact_mod_cast subset_values_card_pos (strictBand α n) (fun i=>(1:ℚ)/i)
  have hB:(0:ℝ)<(subsetValues (Finset.Icc 1 n) (fun i=>(1:ℚ)/i)).card:=by
    exact_mod_cast subset_values_card_pos (Finset.Icc 1 n) (fun i=>(1:ℚ)/i)
  apply (Real.log_le_log_iff hA (Real.rpow_pos_of_pos hB _)).mp
  rw [Real.log_rpow hB]
  exact h

/-- Finite union bound for a height-specific cofactor band. It does
not require enlarging the band to cover different prime heights
in a single interval, so the entropy saving is not diluted. -/
theorem band_height_exception_union (Q:Finset ℕ) (α:ℝ) (P:Finset ℕ)
    (D:ℕ→ℕ) (L B:ℕ) (hD:∀ h∈Q,0<D h)
    (hJ:∀ h∈Q,∀ c∈strictBand α h,0<c ∧ c∣D h)
    (hP:∀ p∈P,p.Prime ∧ L≤p)
    (hsize:∀ h∈Q,∑ c∈strictBand α h,D h/c<L^(B+1)) :
    (Q.biUnion (fun h=>possibleBadPrimes P (numeratorValues (strictBand α h) (D h)))).card≤
      B*∑ h∈Q,((subsetValues (strictBand α h) (fun c=>(1:ℚ)/c)).card-1) := by
  classical
  calc
    _≤∑ h∈Q,(possibleBadPrimes P (numeratorValues (strictBand α h) (D h))).card:=Finset.card_biUnion_le
    _≤∑ h∈Q,((subsetValues (strictBand α h) (fun c=>(1:ℚ)/c)).card-1)*B:=
      Finset.sum_le_sum (fun h hh=>common_pool_exception_budget _ P (D h) L B (hD h hh) (hJ h hh) hP (hsize h hh))
    _=_:=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro h hh;ring

#print axioms uniform_band_value_bound
#print axioms band_height_exception_union
end Erdos287

namespace Erdos287
/-- Actual selected cofactors are in their own strict band whenever
a/M is bounded below by a ratio strictly larger than alpha. -/
theorem actual_cofactors_strict_band (A:Finset ℕ) (a M p:ℕ)
    (α β:ℝ) (hα:0≤α) (hβ:α<β)
    (hM:0<M) (hp:0<p) (hlo:β*(M:ℝ)≤a)
    (hA:∀ n∈A,0<n ∧ a≤n ∧ n≤M) :
    ordinaryRowCofactors A p⊆strictBand α (M/p) := by
  intro c hc
  have hmem: p*c∈A:=(ordinary_row_image_mem A p c hp).mp hc
  obtain ⟨hpos,ha,hM'⟩:=hA _ hmem
  have hMp:(0:ℝ)<M:=by exact_mod_cast hM
  have hpcR:(0:ℝ)<p:=by exact_mod_cast hp
  have hdivR:((M/p:ℕ):ℝ)*(p:ℝ)≤M:=by
    exact_mod_cast Nat.div_mul_le_self M p
  have hc0:0<c:=by
    by_contra! h
    have hc:c=0:=by omega
    simp [hc] at hpos
  have haR:(a:ℝ)≤(p:ℝ)*(c:ℝ):=by exact_mod_cast ha
  have hαM:α*(M:ℝ)<β*M:=mul_lt_mul_of_pos_right hβ hMp
  have hαdiv:α*((M/p:ℕ):ℝ)*(p:ℝ)≤α*M:=by
    nlinarith [mul_le_mul_of_nonneg_left hdivR hα]
  have hcR:α*((M/p:ℕ):ℝ)<(c:ℝ):=lt_of_mul_lt_mul_right (by nlinarith : (α*((M/p:ℕ):ℝ))*(p:ℝ)<(c:ℝ)*(p:ℝ)) hpcR.le
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc0,?_⟩,hcR⟩
  exact (Nat.le_div_iff_mul_le hp).2 (by simpa [mul_comm] using hM')

/-- Membership of an exceptional prime in the uniform union of
height-specific bands follows from a nonempty actual selected row. -/
theorem actual_selected_prime_band_exception (A P:Finset ℕ) (a M p Q:ℕ)
    [Fact p.Prime] (α β:ℝ) (D:ℕ→ℕ)
    (hα:0≤α) (hβ:α<β) (hM:0<M) (hlo:β*(M:ℝ)≤a)
    (hpp:p∈P) (hpM:p≤M) (hh:M<p*p) (hQ:M/p≤Q)
    (hA:∀ n∈A,0<n∧a≤n∧n≤M)
    (hD:0<D (M/p)) (hdiv:∀ c∈strictBand α (M/p),c∣D (M/p))
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0)
    (hsel:(ordinaryRowCofactors A p).Nonempty):
    p∈(Finset.Icc 1 Q).biUnion (fun H=>possibleBadPrimes P (numeratorValues (strictBand α H) (D H))) := by
  classical
  have hp:Nat.Prime p:=Fact.out
  have hk:0<M/p:=Nat.div_pos hpM hp.pos
  have hj:=actual_cofactors_strict_band A a M p α β hα hβ hM hp.pos hlo hA
  have he:=common_pool_retained_exception A (strictBand α (M/p)) P M p (D (M/p))
    hpp hpM hh (fun n hn=>⟨(hA n hn).1,(hA n hn).2.2⟩) hj hD hdiv hpass hsel
  exact Finset.mem_biUnion.mpr ⟨M/p,Finset.mem_Icc.mpr ⟨hk,hQ⟩,he⟩
#print axioms actual_cofactors_strict_band
#print axioms actual_selected_prime_band_exception
end Erdos287

namespace Erdos287
/-- Uniform finite budget: the entropy saving applies simultaneously
to every cofactor height up to Q, with a fixed small-height overhead.
The union counts prime divisors of nonzero numerators only. -/
theorem uniform_band_height_exception_bound (α0:ℝ) (ha:0<α0):
    ∃ δ:ℝ,0<δ ∧ δ<1 ∧ ∃ N:ℕ,∀ Q L B:ℕ,∀ α≥α0,∀ P:Finset ℕ,
      (∀ p∈P,p.Prime∧L≤p) →
      (∀ h∈Finset.Icc 1 Q,∑ c∈strictBand α h,Nat.lcmUpto h/c<L^(B+1)) →
      (((Finset.Icc 1 Q).biUnion (fun h=>possibleBadPrimes P
        (numeratorValues (strictBand α h) (Nat.lcmUpto h)))).card:ℝ)≤
        (B:ℝ)*((N:ℝ)*2^N+(Q:ℝ)*
          ((subsetValues (Finset.Icc 1 Q) (fun c=>(1:ℚ)/c)).card:ℝ)^(1-δ)) := by
  classical
  obtain ⟨δ,hδ,hδ1,N,hN⟩:=uniform_band_value_bound α0 ha
  refine ⟨δ,hδ,hδ1,N,?_⟩
  intro Q L B α hα P hP hsize
  let T:=Finset.Icc 1 Q
  let S:=T.filter (fun h=>h<N)
  let R:=T.filter (fun h=>N≤h)
  let v:=fun h=>(subsetValues (strictBand α h) (fun c=>(1:ℚ)/c)).card
  let F:=fun h=>(subsetValues (Finset.Icc 1 h) (fun c=>(1:ℚ)/c)).card
  have hJ:∀ h∈T,∀ c∈strictBand α h,0<c ∧ c∣Nat.lcmUpto h:=by
    intro h hh c hc
    have hI: c∈Finset.Icc 1 h:=(Finset.mem_filter.mp hc).1
    exact ⟨(Finset.mem_Icc.mp hI).1,Finset.dvd_lcm (f:=id) hI⟩
  have hu:=band_height_exception_union T α P Nat.lcmUpto L B
    (fun h hh=>Nat.lcmUpto_pos h) hJ hP hsize
  have huR:(((T.biUnion (fun h=>possibleBadPrimes P (numeratorValues (strictBand α h) (Nat.lcmUpto h)))).card:ℕ):ℝ)≤
      (B:ℝ)*∑ h∈T,((v h-1:ℕ):ℝ):=by exact_mod_cast hu
  have hp:S∪R=T:=by
    ext x
    simp only [S,R,Finset.mem_union,Finset.mem_filter]
    by_cases hh:x<N <;> simp [hh,show N≤x ↔ ¬x<N by omega]
  have hd:Disjoint S R:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1:x<N:=(Finset.mem_filter.mp hx).2
    have h2:N≤x:=(Finset.mem_filter.mp hy).2
    omega
  have hsmall:∀ h∈S,((v h-1:ℕ):ℝ)≤(2:ℝ)^N:=by
    intro h hh
    have hlt:h<N:=(Finset.mem_filter.mp hh).2
    have hcard:(strictBand α h).card≤h:=by
      simpa [strictBand] using Finset.card_filter_le (Finset.Icc 1 h) (fun i:ℕ=>α*(h:ℝ)<(i:ℝ))
    have hc:v h≤2^(strictBand α h).card:=Finset.card_image_le.trans (by rw [Finset.card_powerset])
    have hj:v h-1≤2^N:=(Nat.sub_le _ _).trans (hc.trans (Nat.pow_le_pow_right (by decide) (hcard.trans hlt.le)))
    exact_mod_cast hj
  have hSc:S.card≤N:=by
    have hh:S⊆Finset.range N:=fun h hh=>Finset.mem_range.mpr (Finset.mem_filter.mp hh).2
    simpa using Finset.card_le_card hh
  have hlarge:∀ h∈R,((v h-1:ℕ):ℝ)≤(F Q:ℝ)^(1-δ):=by
    intro h hh
    obtain ⟨hT,hN'⟩:=Finset.mem_filter.mp hh
    have hQ:h≤Q:=(Finset.mem_Icc.mp hT).2
    have hF:F h≤F Q:=Finset.card_le_card (subset_values_mono _ _ _ (Finset.Icc_subset_Icc_right hQ))
    have hv:(v h:ℝ)≤(F h:ℝ)^(1-δ):=hN h hN' α hα
    exact (by exact_mod_cast Nat.sub_le (v h) 1 : ((v h-1:ℕ):ℝ)≤v h).trans
      (hv.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hF) (by linarith)))
  have hRc:R.card≤Q:=by
    simpa [T] using Finset.card_filter_le T (fun h=>N≤h)
  have hs:∑ h∈S,((v h-1:ℕ):ℝ)≤(N:ℝ)*2^N:=by
    calc
      _≤∑ _h∈S,(2:ℝ)^N:=Finset.sum_le_sum hsmall
      _=(S.card:ℝ)*2^N:=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by positivity)
  have hr:∑ h∈R,((v h-1:ℕ):ℝ)≤(Q:ℝ)*(F Q:ℝ)^(1-δ):=by
    calc
      _≤∑ _h∈R,(F Q:ℝ)^(1-δ):=Finset.sum_le_sum hlarge
      _=(R.card:ℝ)*(F Q:ℝ)^(1-δ):=by simp
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hRc) (Real.rpow_nonneg (by positivity) _)
  rw [←hp,Finset.sum_union hd] at huR
  have hfin:=huR.trans (mul_le_mul_of_nonneg_left (add_le_add hs hr) (by positivity))
  rw [hp] at hfin
  exact hfin
#print axioms uniform_band_height_exception_bound
end Erdos287
