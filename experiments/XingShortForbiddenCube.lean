import XingShortForbiddenSet
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- If a high-compatible pattern exists, the short-row forced omissions
admit a canonical gap-safe baseline and a protected exact-sum cube.
This transfers the geometry, not the high compatibility of the baseline. -/
theorem xing_short_forbidden_cube (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B A:Finset ℕ,∀ a:ℕ,∀ r:ℕ,
      0<a→a<2^(3*h-1)→2^y≤2^(3*h)→J≤2^(3*h)→B.card≤2^(5*h/2-1)→
      A⊆Finset.Icc a (2^(3*h))→gapSafe A a (2^(3*h))→
      let Q:=xingOddLCM (2^y)
      let F:=xingShortForbidden a (2^(3*h)) (2^y) J
      let P:=xingParityBaseline a (2^(3*h)) (F.filter fun n=>n%2=0)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      (2^(3*h))∈B→
      Nat.lcmUpto (2^(3*h))/Q∣∑ n∈A,Nat.lcmUpto (2^(3*h))/n→
      0<r→(∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q→(r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4→
      ∃ T⊆S,gapSafe (P∪T) a (2^(3*h)) ∧ Disjoint (P∪T) F∧
        ∑ n∈P∪T,(1:ℚ)/n=(∑ n∈P,(1:ℚ)/n)+(r:ℚ)/Q := by
  filter_upwards [xing_both_contact_middle_grid k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B A a r ha hal hyb hJb' hB hA hg
  dsimp
  let M:ℕ:=2^(3*h)
  let Q:=xingOddLCM (2^y)
  let F:=xingShortForbidden a M (2^y) J
  let P:=xingParityBaseline a M (F.filter fun n=>n%2=0)
  let S:=((Finset.Icc (2^(3*h-1)) M).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad M J)
  intro hMB hp hr hlo hhi
  have hab:a≤M:=hal.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd:=xing_short_forbidden_disjoint A a M (2^y) J ha (by positivity) hyb hJ hJb' hA hp
  obtain ⟨T,hT,he,hcontact⟩:=hs J hJ hJb hJL B r hB hr hlo hhi
  have hS:∀ n∈T,Odd n∧a<n∧n<M∧n∉F∧n-1∉F∧n+1∉F:=by
    intro n hn
    have hm:=Finset.mem_sdiff.mp (hT hn)
    obtain ⟨hI,h0,hdiv,_⟩:=Finset.mem_filter.mp hm.1
    have hI':=Finset.mem_Icc.mp hI
    have hlt:n<M:=lt_of_le_of_ne hI'.2 (fun h=>hm.2 (Finset.mem_union_left _ (h.symm ▸ hMB)))
    exact ⟨Odd.of_dvd_nat (xing_odd_lcm_odd _) hdiv,hal.trans_le hI'.1,hlt,
      xing_short_forbidden_protection a M (2^y) J n ha (by positivity) h0 hdiv (hcontact n hn)⟩
  have hF:F⊆Finset.Icc a M:=Finset.filter_subset _ _
  obtain ⟨hdis,hcube⟩:=xing_forbidden_parity_cube a M F T A hab hA hF hg hd hS
  obtain ⟨hgap,havoid⟩:=hcube T Finset.Subset.rfl
  exact ⟨T,hT,hgap,havoid,by rw [Finset.sum_union hdis,he]⟩

#print axioms xing_short_forbidden_cube
end Erdos287
