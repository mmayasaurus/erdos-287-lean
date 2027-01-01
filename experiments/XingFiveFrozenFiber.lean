import XingFiveCofactorFreeze
import XingFrozenGridFiber
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Any five-cofactor frozen sites reduce the size of a grid fiber,
even when arbitrary signed exchanges are allowed. -/
theorem xing_five_frozen_fiber (C:Finset (Finset ℕ)) (A U F:Finset ℕ)
    (M K:ℕ) (hF:F⊆U) (hA:A⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M<6*p^e∧35<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hC:∀ T∈C,T⊆U∧((∑ n∈A,(1:ℚ)/n)-(∑ n∈T,(1:ℚ)/n)).den∣K):
    C.card≤2^(U.card-F.card):=by
  have hagree:∀ T∈C,∀ n∈F,n∈A↔n∈T:=by
    intro T hT n hn
    obtain ⟨p,e,hp,he,hM,hl,hK,hd⟩:=hFactor n hn
    exact xing_five_cofactor_freeze A T U M K p e hp he hA (hC T hT).1 hU hK hM hl (hC T hT).2 n (hF hn) hd
  rw [←Finset.card_sdiff_of_subset hF,←Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun T:Finset ℕ=>T\F)
  · intro T hT
    have hTc:T∈C:=hT
    exact Finset.mem_powerset.mpr (fun n hn=>Finset.mem_sdiff.mpr ⟨(hC T hTc).1 (Finset.mem_sdiff.mp hn).1,(Finset.mem_sdiff.mp hn).2⟩)
  · intro T hT V hV heq
    ext n
    by_cases hn:n∈F
    · exact (hagree T hT n hn).symm.trans (hagree V hV n hn)
    · have e:=congrArg (fun S:Finset ℕ=>n∈S) heq
      simpa [hn] using e
#print axioms xing_five_frozen_fiber
end
end Erdos287
