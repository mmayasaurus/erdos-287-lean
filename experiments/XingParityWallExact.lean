import XingParityWallReserve
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Exact target correction on a parity baseline with an arbitrary
power-sized set of forbidden evens. Unlike the hole count for a dense
mask, this charges only the deliberately forbidden evens. -/
theorem xing_parity_wall_exact (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ F:Finset ℕ,∀ a b r:ℕ,∀ z:ℚ,
      a≤b → a∉F → b∉F → (∀ n∈F,n%2=0) →
      2+3*F.card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let B:=({a,b}:Finset ℕ)∪(F.biUnion fun j=>({j-1,j,j+1}:Finset ℕ))
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      let A:=xingParityBaseline a b F
      0<r → (∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q →
      (r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      (∑ n∈A,(1:ℚ)/n)+(r:ℚ)/Q=z →
      ∃ T⊆S,gapSafe (A∪T) a b ∧ ∑ n∈A∪T,(1:ℚ)/n=z := by
  filter_upwards [xing_middle_grid k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro F a b r z hab ha hb hF hc
  dsimp
  let Q:=xingOddLCM (2^y)
  let B:=({a,b}:Finset ℕ)∪(F.biUnion fun j=>({j-1,j,j+1}:Finset ℕ))
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
  let A:=xingParityBaseline a b F
  intro hr hlo hhi hsum
  have hB:B.card≤2^(5*h/2):=by
    have he:=xing_reserve_bad_card F ∅ a b
    simpa [xingReserveBad,B] using he.trans (by simpa using hc)
  obtain ⟨T,hT,he⟩:=hs B r hB hr hlo hhi
  have hd:Disjoint A S:=by
    apply xing_parity_pool_disjoint
    intro n hn
    obtain ⟨hm,hnB⟩:=Finset.mem_sdiff.mp hn
    have hnd: n∣Q:=(Finset.mem_filter.mp hm).2.2
    exact ⟨Odd.of_dvd_nat (xing_odd_lcm_odd (2^y)) hnd,
      fun h=>hnB (Finset.mem_union_left _ h),fun h=>hnB (Finset.mem_union_right _ h)⟩
  refine ⟨T,hT,xing_parity_wall_gap a b F T hab ha hb hF,?_⟩
  rw [Finset.sum_union (hd.mono_right hT),he]
  exact hsum

#print axioms xing_parity_wall_exact
end Erdos287
