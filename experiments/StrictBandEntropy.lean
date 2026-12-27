import TerminalEntropyChargeBounds
open Filter
open scoped BigOperators Topology
namespace Erdos287

/-- Strict proportional entropy deficit for every fixed positive
relative lower endpoint, at all sufficiently large heights.
The bound is uniform for all larger relative lower endpoints. -/
theorem eventual_strict_band_entropy (α:ℝ) (hα:0<α) :
    ∃ δ:ℝ,0<δ ∧ ∃ N:ℕ,∀ n≥N,
      δ*fullEntropy n≤bandDeficit α n := by
  classical
  let J:ℕ:=⌈1/α⌉₊
  have hJreal:(1/α:ℝ)≤J:=Nat.le_ceil _
  have hJ:0<J:=by
    have hh:(0:ℝ)<1/α:=by positivity
    by_contra! h
    have hz:J=0:=by omega
    rw [hz,Nat.cast_zero] at hJreal
    linarith
  have hJα:1≤α*(J:ℝ):=by
    have hh:1≤(J:ℝ)*α:=(div_le_iff₀ hα).mp hJreal
    simpa [mul_comm] using hh
  obtain ⟨B,hB⟩:=eventual_actual_entropy_recursions α hα.le
  obtain ⟨C,hC⟩:=eventually_marker_count_upper
  obtain ⟨E,hE⟩:=eventually_fixed_marker_child_count J hJ
  let N0:=max (max (max B C) E) (max J 2)
  let K:ℝ:=11+2*(N0:ℝ)*Real.log 2
  let ell:ℝ:=Real.log (1+(1:ℝ)/2^(J-1:ℕ))
  let c:ℝ:=1/(2*(J:ℝ)*(J+1))
  let δ:ℝ:=ell*c/K
  have hK:0<K:=by dsimp [K];positivity
  have hc:0<c:=by dsimp [c];positivity
  have hell:0<ell:=by
    dsimp [ell]
    apply Real.log_pos
    have h : 0 < (1:ℝ)/2^(J-1:ℕ) := by positivity
    linarith
  have hδ:0<δ:=div_pos (mul_pos hell hc) hK
  refine ⟨δ,hδ,N0+1,?_⟩
  intro n hn
  have hi:∀ m:ℕ,N0<m→δ*fullEntropy m≤bandDeficit α m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let Y:=markerCutoff m
      let P:=markerPrimes m Y
      let T:=P.filter (fun p=>m/p≤N0)
      let I:=P.filter (fun p=>N0<m/p)
      let L:=P.filter (fun p=>m/p=J)
      have hB':B≤m:=by dsimp [N0] at hm;omega
      have hC':C≤m:=by dsimp [N0] at hm;omega
      have hE':E≤m:=by dsimp [N0] at hm;omega
      have hJ':J≤N0:=by dsimp [N0];omega
      have hm2:2≤m:=by dsimp [N0] at hm;omega
      have hl:0<Real.log (m:ℝ):=Real.log_pos (by exact_mod_cast (show 1<m by omega))
      have hcharge:0≤(m:ℝ)/Real.log m:=by positivity
      obtain ⟨hfull,hdef,hcore⟩:=hB m hB'
      change fullEntropy m=poolEntropy (smoothSites m Y)+∑ p∈P,fullEntropy (m/p) at hfull
      change (∑ p∈P,bandDeficit α (m/p))≤bandDeficit α m at hdef
      change poolEntropy (smoothSites m Y)≤11*(m:ℝ)/Real.log m at hcore
      have hPcard: (P.card:ℝ)≤2*(m:ℝ)/Real.log m:=hC m hC' Y
      have hLc:c*(m:ℝ)/Real.log m≤L.card:=hE m hE'
      have hsub:L⊆T:=by
        intro p hp
        obtain ⟨hpp,hpe⟩:=Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hpp,by rw [hpe];exact hJ'⟩
      have hTsub:T⊆P:=Finset.filter_subset _ _
      have hdis:Disjoint T I:=by
        apply Finset.disjoint_left.mpr
        intro p ht hi
        have h1: m/p≤N0:=(Finset.mem_filter.mp ht).2
        have h2:N0<m/p:=(Finset.mem_filter.mp hi).2
        omega
      have hpart:T∪I=P:=by
        ext p
        simp only [T,I,Finset.mem_union,Finset.mem_filter]
        by_cases h:m/p≤N0 <;> simp [h,show N0<m/p ↔ ¬m/p≤N0 by omega]
      have hterminal:∀ p∈T,fullEntropy (m/p)≤(N0:ℝ)*Real.log 2:=by
        intro p hp
        have ht:(m/p:ℕ)≤N0:=(Finset.mem_filter.mp hp).2
        have hh:=pool_entropy_le_card (Finset.Icc 1 (m/p))
        unfold fullEntropy
        have hcard:(Finset.Icc 1 (m/p)).card=m/p:=by simp
        rw [hcard] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (Real.log_nonneg (by norm_num)))
      have hsumT: (∑ p∈T,fullEntropy (m/p))≤(T.card:ℝ)*((N0:ℝ)*Real.log 2):=by
        calc
          _≤∑ _p∈T,((N0:ℝ)*Real.log 2):=Finset.sum_le_sum hterminal
          _=_:=by simp
      have hTcard:(T.card:ℝ)≤2*(m:ℝ)/Real.log m:=
        (by exact_mod_cast Finset.card_le_card hTsub : (T.card:ℝ)≤P.card).trans hPcard
      have hsLocal:poolEntropy (smoothSites m Y)+(∑ p∈T,fullEntropy (m/p))≤K*((m:ℝ)/Real.log m):=by
        have hh:=hsumT.trans (mul_le_mul_of_nonneg_right hTcard (by positivity : 0≤(N0:ℝ)*Real.log 2))
        dsimp [K]
        rw [mul_div_assoc] at hcore hh
        nlinarith
      have hLeaf:∀ p∈L,ell≤bandDeficit α (m/p):=by
        intro p hp
        have he:m/p=J:=(Finset.mem_filter.mp hp).2
        rw [he]
        exact fixed_leaf_band_deficit α J hJ hJα
      have hsumL:ell*(L.card:ℝ)≤∑ p∈L,bandDeficit α (m/p):=by
        rw [mul_comm]
        simpa using Finset.sum_le_sum hLeaf
      have hsumD:ell*(L.card:ℝ)≤∑ p∈T,bandDeficit α (m/p):=
        hsumL.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _=>band_deficit_nonneg α (m/p)))
      have hlocal:=entropy_leaf_charge ({0}:Finset ℕ) (fun _=>(m:ℝ)/Real.log m)
        (poolEntropy (smoothSites m Y)+(∑ p∈T,fullEntropy (m/p)))
        (∑ p∈T,bandDeficit α (m/p)) K c ell L.card hK hc.le hell.le
        (by simpa using hsLocal) (by simpa [mul_div_assoc] using hLc) hsumD
      have hinner:∀ p∈I,δ*fullEntropy (m/p)≤bandDeficit α (m/p):=by
        intro p hp
        obtain ⟨hpp,hgt⟩:=Finset.mem_filter.mp hp
        have hpr:Nat.Prime p:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hpp).1).2
        have hlt:m/p<m:=Nat.div_lt_self (by omega) hpr.one_lt
        exact ih (m/p) hlt hgt
      have hsumI:=Finset.sum_le_sum hinner
      rw [←Finset.mul_sum] at hsumI
      rw [←hpart,Finset.sum_union hdis] at hfull hdef
      change δ*(poolEntropy (smoothSites m Y)+(∑ p∈T,fullEntropy (m/p)))≤_ at hlocal
      nlinarith
  exact hi n (by omega)
#print axioms eventual_strict_band_entropy
end Erdos287

namespace Erdos287
/-- The entropy saving is uniform for every lower endpoint ratio
at least alpha0. The saving is capped below one explicitly. -/
theorem uniform_strict_band_entropy (α0:ℝ) (ha:0<α0) :
    ∃ δ:ℝ,0<δ ∧ δ<1 ∧ ∃ N:ℕ,∀ n≥N,∀ α≥α0,
      poolEntropy (strictBand α n)≤(1-δ)*fullEntropy n := by
  obtain ⟨δ,hδ,N,hN⟩:=eventual_strict_band_entropy α0 ha
  refine ⟨min δ (1/2),lt_min hδ (by norm_num),?_,N,?_⟩
  · exact (min_le_right _ _).trans_lt (by norm_num)
  intro n hn α hα
  have hs:strictBand α n⊆strictBand α0 n:=by
    intro j hj
    obtain ⟨hjI,hjα⟩:=Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjI,(mul_le_mul_of_nonneg_right hα (by positivity : 0≤(n:ℝ))).trans_lt hjα⟩
  have hh:=pool_entropy_mono _ _ hs
  have hf:0≤fullEntropy n:=pool_entropy_nonneg _
  have hd:=hN n hn
  unfold bandDeficit at hd
  have hd':min δ (1/2)*fullEntropy n≤δ*fullEntropy n:=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hf
  nlinarith
#print axioms uniform_strict_band_entropy
end Erdos287
