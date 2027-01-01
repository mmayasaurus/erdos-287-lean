import XingProperContactDyadicBudget
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- All short prime-power contacts (ordinary and proper) can be
excluded from the exact grid while retaining half the deletion budget. -/
theorem xing_both_contact_middle_grid (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B:Finset ℕ,∀ r:ℕ,B.card≤2^(5*h/2-1)→
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      0<r→(∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q→(r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4→
      ∃ T⊆S,∑ n∈T,(1:ℚ)/n=(r:ℚ)/Q ∧
        ∀ n∈T,∀ q e j:ℕ,q.Prime→0<e→q^e≤2^(3*h)→0<j→j≤J→n-1≠j*q^e∧n+1≠j*q^e := by
  filter_upwards [xing_protected_middle_grid k d hk,xing_proper_contact_dyadic_budget d,eventually_ge_atTop (1:ℕ)] with h hh hb h1
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B r hB
  dsimp
  intro hr hlo hhi
  have hJb':J≤2^(d*(Nat.log 2 (3*h)+1)):=hJb.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega : h-y≤3*h)) 1)))
  let Bad:=xingProperContactBad (2^(3*h)) J
  have hbad:Bad.card≤2^(5*h/2-1):=hb J hJb'
  have hB':(B∪Bad).card≤2^(5*h/2):=by
    have hc:=Finset.card_union_le B Bad
    have he:(2:ℕ)^(5*h/2)=2^(5*h/2-1)*2:=by
      conv_lhs=>rw [show 5*h/2=5*h/2-1+1 by omega,pow_add,pow_one]
    omega
  obtain ⟨T,hT,he⟩:=hs J hJ hJb hJL (B∪Bad) r hB' hr hlo hhi
  refine ⟨T,hT,he,?_⟩
  intro n hn q e j hq he0 hqM hj hjJ
  have hmem:=hT hn
  have hsafe:∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2.2.2
  have hnb:n∉Bad:=fun h=> (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_right _ h)
  by_cases he1:e=1
  · subst e;simpa using hsafe q j hq hj hjJ
  · constructor
    · intro hc
      exact hnb (xing_proper_contact_bad_contains _ J n q e j hq.two_le (by omega) hqM hj hjJ (Or.inr hc))
    · intro hc
      exact hnb (xing_proper_contact_bad_contains _ J n q e j hq.two_le (by omega) hqM hj hjJ (Or.inl hc))

#print axioms xing_both_contact_middle_grid
end Erdos287
