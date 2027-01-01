import XingShortForbiddenSet
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- If a high-compatible pattern exists, the short-row forced omissions
admit a canonical gap-safe baseline and a protected exact-sum cube.
This transfers the geometry, not the high compatibility of the baseline.
The endpoint is truncated before the dyadic scale ceiling; the removed
suffix is charged to B, avoiding the unique top power-of-two obstruction. -/
theorem xing_truncated_short_forbidden_cube (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B A:Finset ℕ,∀ a b:ℕ,∀ r:ℕ,
      0<a→a<2^(3*h-1)→a≤b→b≤2^(3*h)→2^y≤2^(3*h)→J≤2^(3*h)→B.card≤2^(5*h/2-1)→
      A⊆Finset.Icc a b→gapSafe A a b→
      let Q:=xingOddLCM (2^y)
      let F:=(xingShortForbidden a (2^(3*h)) (2^y) J).filter fun n=>n≤b
      let P:=xingParityBaseline a b (F.filter fun n=>n%2=0)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      (∀ n∈Finset.Icc b (2^(3*h)),n∈B)→
      Nat.lcmUpto (2^(3*h))/Q∣∑ n∈A,Nat.lcmUpto (2^(3*h))/n→
      0<r→(∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q→(r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4→
      ∃ T⊆S,gapSafe (P∪T) a b ∧ Disjoint (P∪T) F∧
        ∑ n∈P∪T,(1:ℚ)/n=(∑ n∈P,(1:ℚ)/n)+(r:ℚ)/Q := by
  filter_upwards [xing_both_contact_middle_grid k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B A a b r ha hal hab hb hyb hJb' hB hA hg
  dsimp
  let M:ℕ:=2^(3*h)
  let Q:=xingOddLCM (2^y)
  let F:=(xingShortForbidden a M (2^y) J).filter fun n=>n≤b
  let P:=xingParityBaseline a b (F.filter fun n=>n%2=0)
  let S:=((Finset.Icc (2^(3*h-1)) M).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad M J)
  intro hMB hp hr hlo hhi
  have hAM:A⊆Finset.Icc a M:=fun n hn=>Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2.trans hb⟩
  have hd:= (xing_short_forbidden_disjoint A a M (2^y) J ha (by positivity) hyb hJ hJb' hAM hp).mono_right (show F⊆xingShortForbidden a M (2^y) J from Finset.filter_subset _ _)
  obtain ⟨T,hT,he,hcontact⟩:=hs J hJ hJb hJL B r hB hr hlo hhi
  have hS:∀ n∈T,Odd n∧a<n∧n<b∧n∉F∧n-1∉F∧n+1∉F:=by
    intro n hn
    have hm:=Finset.mem_sdiff.mp (hT hn)
    obtain ⟨hI,h0,hdiv,_⟩:=Finset.mem_filter.mp hm.1
    have hI':=Finset.mem_Icc.mp hI
    have hlt:n<b:=by
      by_contra! h
      exact hm.2 (Finset.mem_union_left _ (hMB n (Finset.mem_Icc.mpr ⟨h,hI'.2⟩)))
    obtain ⟨h1,h2,h3⟩:=xing_short_forbidden_protection a M (2^y) J n ha (by positivity) h0 hdiv (hcontact n hn)
    exact ⟨Odd.of_dvd_nat (xing_odd_lcm_odd _) hdiv,hal.trans_le hI'.1,hlt,
      fun h=>h1 (Finset.mem_filter.mp h).1,fun h=>h2 (Finset.mem_filter.mp h).1,fun h=>h3 (Finset.mem_filter.mp h).1⟩
  have hF:F⊆Finset.Icc a b:=by
    intro n hn
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).1,h2⟩
  obtain ⟨hdis,hcube⟩:=xing_forbidden_parity_cube a b F T A hab hA hF hg hd hS
  obtain ⟨hgap,havoid⟩:=hcube T Finset.Subset.rfl
  exact ⟨T,hT,hgap,havoid,by rw [Finset.sum_union hdis,he]⟩

#print axioms xing_truncated_short_forbidden_cube
end Erdos287
