import XingCompatibleProtectedMask
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The protected exact grid can be inserted into a parity baseline
without touching any forbidden short-row prime-power positions.
The original baseline compatibility and target grid remain hypotheses. -/
theorem xing_both_contact_insertion (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B E O:Finset ℕ,∀ a b r:ℕ,∀ z:ℚ,
      B.card≤2^(5*h/2-1)→a≤b→a∉E→b∉E→
      (∀ n∈E,n%2=0)→(∀ n∈O,n%2=1)→
      (∀ n∈O,n-1∉E∧n+1∉E∧n≠a∧n≠b)→
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      (∀ n∈S,a<n∧n<b∧n∉O∧n-1∉E∧n+1∉E)→
      0<r→(∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q→(r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4→
      (∑ n∈xingParityBaseline a b E,(1:ℚ)/n)+(r:ℚ)/Q=z→
      ∃ T⊆S,gapSafe (xingParityBaseline a b E∪T) a b ∧
        Disjoint (xingParityBaseline a b E∪T) O∧∑ n∈xingParityBaseline a b E∪T,(1:ℚ)/n=z := by
  filter_upwards [xing_both_contact_middle_grid k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B E O a b r z hB hab ha hb hE hO hcontact
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
  intro hS hr hlo hhi hz
  obtain ⟨T,hT,he,_⟩:=hs J hJ hJb hJL B r hB hr hlo hhi
  have hgeo:∀ n∈S,Odd n∧a<n∧n<b∧n∉O∧n-1∉E∧n+1∉E:=by
    intro n hn
    have hd:n∣Q:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hn).1).2.2.1
    exact ⟨Odd.of_dvd_nat (xing_odd_lcm_odd (2^y)) hd,hS n hn⟩
  obtain ⟨_,_,hdis,hgap⟩:=xing_protected_odd_insertion a b E O S hab ha hb hE hO hcontact hgeo
  have hd:Disjoint (xingParityBaseline a b E) T:=hdis.mono_right hT
  refine ⟨T,hT,(hgap T hT).1,(hgap T hT).2,?_⟩
  rw [Finset.sum_union hd,he,hz]

#print axioms xing_both_contact_insertion
end Erdos287
