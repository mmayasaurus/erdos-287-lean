import ActualMarkerPartition
open scoped BigOperators
namespace Erdos287
theorem actual_full_entropy_recursion (n Y:ℕ) (hY:n<Y*Y)
    (hsmall:∀ p∈markerPrimes n Y,
      Real.log (Nat.lcmUpto (n/p):ℝ)+Real.log ((n/p:ℕ):ℝ)<Real.log (p:ℝ)):
    fullEntropy n=poolEntropy (smoothSites n Y)+
      ∑ p∈markerPrimes n Y,fullEntropy (n/p) := by
  have hh:=actual_marker_entropy_exact n Y (Finset.Icc 1 n) (by rfl) hY hsmall
  have hV:Finset.Icc 1 n∩smoothSites n Y=smoothSites n Y:=
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hV] at hh
  unfold fullEntropy
  rw [hh]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hpr:Nat.Prime p:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  rw [marker_row_entropy_scaled n p hpr.pos]
  congr 1
  ext c
  constructor
  · intro hc; exact (Finset.mem_filter.mp hc).1
  · intro hc
    have hh: p*c≤n:=by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le hpr.pos).mp (Finset.mem_Icc.mp hc).2
    exact Finset.mem_filter.mpr ⟨hc,Finset.mem_Icc.mpr ⟨Nat.mul_pos hpr.pos (Finset.mem_Icc.mp hc).1,hh⟩⟩

theorem actual_band_entropy_deficit_recursion (α:ℝ) (n Y:ℕ) (ha:0≤α)
    (hY:n<Y*Y)
    (hsmall:∀ p∈markerPrimes n Y,
      Real.log (Nat.lcmUpto (n/p):ℝ)+Real.log ((n/p:ℕ):ℝ)<Real.log (p:ℝ)):
    (∑ p∈markerPrimes n Y,bandDeficit α (n/p))≤bandDeficit α n := by
  have hfull:=actual_full_entropy_recursion n Y hY hsmall
  have hband:=actual_marker_entropy_exact n Y (strictBand α n) (Finset.filter_subset _ _) hY hsmall
  have hcore:=pool_entropy_mono (strictBand α n∩smoothSites n Y) (smoothSites n Y) Finset.inter_subset_right
  have hchild:∀ p∈markerPrimes n Y,
    poolEntropy (strictBand α n∩markerRow n p)≤poolEntropy (strictBand α (n/p)):=by
    intro p hp
    have hpr:Nat.Prime p:=(Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    rw [marker_row_entropy_scaled n p hpr.pos]
    apply pool_entropy_mono
    intro c hc
    obtain ⟨hcI,hcx⟩:=Finset.mem_filter.mp hc
    have hcx' := Finset.mem_filter.mp hcx
    have hprod:(p:ℝ)*(c:ℝ)=((p*c:ℕ):ℝ):=by push_cast;ring
    have hlo:α*(n:ℝ)<(p:ℝ)*(c:ℝ):=by rw [hprod]; exact hcx'.2
    have hhi:p*c≤n:=(Finset.mem_Icc.mp hcx'.1).2
    have hh:=inherited_band_child n c p α hpr.pos ha hlo hhi
    exact Finset.mem_filter.mpr ⟨hcI,hh.1⟩
  have hs:=Finset.sum_le_sum hchild
  unfold bandDeficit
  rw [Finset.sum_sub_distrib,hfull,hband]
  linarith
#print axioms actual_full_entropy_recursion
#print axioms actual_band_entropy_deficit_recursion
end Erdos287
