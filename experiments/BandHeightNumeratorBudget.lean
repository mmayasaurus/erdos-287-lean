import BandEntropyExceptionTransfer
open scoped BigOperators
namespace Erdos287

/-- Every height up to Q has cleared numerator at most Q*L(Q),
independently of the lower endpoint. This supplies a uniform
finite prime-divisor budget for the exceptional-set union. -/
theorem band_height_numerator_upper (α:ℝ) (h Q:ℕ) (hh:h≤Q) :
    ∑ c∈strictBand α h,Nat.lcmUpto h/c ≤ Q*Nat.lcmUpto Q := by
  classical
  have hc:(strictBand α h).card≤h:=by
    simpa [strictBand] using Finset.card_filter_le (Finset.Icc 1 h) (fun i:ℕ=>α*(h:ℝ)<(i:ℝ))
  have hd:Nat.lcmUpto h∣Nat.lcmUpto Q:=by
    apply Finset.lcm_dvd
    intro d hd
    exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,(Finset.mem_Icc.mp hd).2.trans hh⟩)
  have hle:Nat.lcmUpto h≤Nat.lcmUpto Q:=Nat.le_of_dvd (Nat.lcmUpto_pos Q) hd
  calc
    _≤∑ _c∈strictBand α h,Nat.lcmUpto Q:=
      Finset.sum_le_sum (fun c hc=>(Nat.div_le_self _ _).trans hle)
    _=(strictBand α h).card*Nat.lcmUpto Q:=by simp
    _≤_:=Nat.mul_le_mul_right _ (hc.trans hh)

/-- In the uniform exceptional-set bound it suffices to check
one numerator-height threshold for the largest cofactor Q. -/
theorem strict_band_uniform_exception_one_height (α0:ℝ) (ha:0<α0):
    ∃ δ:ℝ,0<δ ∧ δ<1 ∧ ∃ N:ℕ,∀ Q L B:ℕ,∀ α≥α0,∀ P:Finset ℕ,
      (∀ p∈P,p.Prime∧L≤p) →
      Q*Nat.lcmUpto Q<L^(B+1) →
      (((Finset.Icc 1 Q).biUnion (fun h=>possibleBadPrimes P
        (numeratorValues (strictBand α h) (Nat.lcmUpto h)))).card:ℝ)≤
        (B:ℝ)*((N:ℝ)*2^N+(Q:ℝ)*
          ((subsetValues (Finset.Icc 1 Q) (fun c=>(1:ℚ)/c)).card:ℝ)^(1-δ)) := by
  obtain ⟨δ,hδ,hδ1,N,hN⟩:=uniform_band_height_exception_bound α0 ha
  refine ⟨δ,hδ,hδ1,N,?_⟩
  intro Q L B α hα P hP h
  exact hN Q L B α hα P hP (fun i hi=>(band_height_numerator_upper α i Q (Finset.mem_Icc.mp hi).2).trans_lt h)
#print axioms band_height_numerator_upper
#print axioms strict_band_uniform_exception_one_height
end Erdos287
