import XingMonotoneReserveSupport
import IndependentGapGeometry
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
namespace Erdos287
open Finset Classical
noncomputable section

/-- For the actual integral target, every frozen site is absent.
Adding an arbitrary subset of absent frozen sites keeps the gap rule
but destroys integral mass. This embeds the target family times a full
binary cube into the entire gap-safe family. Thus the exponential
loss is relative to gap-safe patterns, not just to all subsets. -/
theorem xing_log_gap_target_fraction (C:Finset (Finset ℕ))
    (a M K H:ℕ) (F:Finset ℕ) (ha:0<a) (hF:F⊆Icc a M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hC:∀ T∈C,T⊆Icc a M∧gapSafe T a M∧(∑ n∈T,(1:ℚ)/n).den∣K):
    C.card*2^F.card ≤ (((Icc a M).powerset).filter (fun T=>gapSafe T a M)).card := by
  have hdis:∀ T∈C,Disjoint T F:=by
    intro T hT
    have ht:=hC T hT
    have hg:((∑ n∈T,(1:ℚ)/n)-(∑ n∈(∅:Finset ℕ),(1:ℚ)/n)).den∣K:=by simpa using ht.2.2
    apply disjoint_left.mpr
    intro n hn hf
    obtain ⟨p,e,hp,he,hM,hH,hl,hK,hdiv⟩:=hFactor n hf
    have hG:(-(∑ n∈T,(1:ℚ)/n)).den∣K:=by simpa using ht.2.2
    exact xing_monotone_reserve_support ∅ T (Icc a M) ({p}:Finset ℕ) M K id (fun _=>e) (fun _=>H)
      (empty_subset _) ht.1 (by simp)
      (fun n hn=>⟨ha.trans_le (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩)
      (fun q hq=>by
        have h:q=p:=by simpa using hq
        subst q
        exact ⟨hp,he,hK,hM,hH,hl⟩) hG n hn p (by simp) hdiv
  rw [←card_powerset,←card_product]
  apply card_le_card_of_injOn (fun X:Finset ℕ × Finset ℕ=>X.1∪X.2)
  · intro X hx
    have h:=mem_product.mp hx
    have ht:=hC X.1 h.1
    have hs:=mem_powerset.mp h.2
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (union_subset ht.1 (hs.trans hF)),?_⟩
    refine ⟨mem_union_left _ ht.2.1.1,mem_union_left _ ht.2.1.2.1,?_⟩
    intro i hi hm
    rcases ht.2.1.2.2 i hi hm with h|h
    · exact Or.inl (mem_union_left _ h)
    · exact Or.inr (mem_union_left _ h)
  · intro X hx Z hz he
    have hX:=mem_product.mp hx
    have hZ:=mem_product.mp hz
    have hsX:=mem_powerset.mp hX.2
    have hsZ:=mem_powerset.mp hZ.2
    have hdX:=hdis X.1 hX.1
    have hdZ:=hdis Z.1 hZ.1
    apply Prod.ext
    · ext n
      by_cases hn:n∈F
      · exact iff_of_false (fun h=>disjoint_left.mp hdX h hn) (fun h=>disjoint_left.mp hdZ h hn)
      · have e:=congrArg (fun S:Finset ℕ=>n∈S) he
        simpa [show n∉X.2 from fun h=>hn (hsX h),show n∉Z.2 from fun h=>hn (hsZ h)] using e
    · ext n
      by_cases hn:n∈F
      · have e:=congrArg (fun S:Finset ℕ=>n∈S) he
        simpa [show n∉X.1 from fun h=>disjoint_left.mp hdX h hn,show n∉Z.1 from fun h=>disjoint_left.mp hdZ h hn] using e
      · exact iff_of_false (fun h=>hn (hsX h)) (fun h=>hn (hsZ h))
#print axioms xing_log_gap_target_fraction
end
end Erdos287
