import HighCoreActualRowIff
open scoped BigOperators
namespace Erdos287

/-- Inclusion-maximal feasible contact signatures suffice because
every physical contact is a positive cover constraint. -/
theorem maximal_menu_extension (F:Finset (Finset ℕ)) (U:Finset ℕ) (hU:U∈F) :
    ∃ V∈F,U⊆V ∧ ∀ W∈F,V⊆W→W=V := by
  classical
  let G:=F.filter (fun V=>U⊆V)
  have hG:G.Nonempty:=⟨U,Finset.mem_filter.mpr ⟨hU,by rfl⟩⟩
  obtain ⟨V,hV,hmax⟩:=Finset.exists_max_image G Finset.card hG
  have hVF:V∈F:=(Finset.mem_filter.mp hV).1
  have hUV:U⊆V:=(Finset.mem_filter.mp hV).2
  refine ⟨V,hVF,hUV,?_⟩
  intro W hW hVW
  have hWG:W∈G:=Finset.mem_filter.mpr ⟨hW,hUV.trans hVW⟩
  exact (Finset.eq_of_subset_of_card_le hVW (hmax W hWG)).symm

/-- Joint cover feasibility is unchanged if every local menu
is restricted to its inclusion-maximal elements. -/
theorem contact_menu_dominance (P E:Finset ℕ) (F:ℕ→Finset (Finset ℕ)) (l r lp rp:ℕ→ℕ)
    (hE:∀ e∈E,lp e∈P ∧ rp e∈P) :
    (∃ S:ℕ→Finset ℕ,(∀ p∈P,S p∈F p) ∧ ∀ e∈E,l e∈S (lp e) ∨ r e∈S (rp e)) ↔
    (∃ S:ℕ→Finset ℕ,(∀ p∈P,S p∈F p ∧ ∀ W∈F p,S p⊆W→W=S p) ∧
      ∀ e∈E,l e∈S (lp e) ∨ r e∈S (rp e)) := by
  classical
  constructor
  · rintro ⟨S,hS,hcover⟩
    have hex:∀ p:ℕ,∃ V:Finset ℕ,p∈P→V∈F p ∧ S p⊆V ∧ ∀ W∈F p,V⊆W→W=V:=by
      intro p
      by_cases hp:p∈P
      · obtain ⟨V,hV,hsub,hmax⟩:=maximal_menu_extension (F p) (S p) (hS p hp)
        exact ⟨V,fun _=>⟨hV,hsub,hmax⟩⟩
      · exact ⟨∅,fun h=>False.elim (hp h)⟩
    choose V hV using hex
    refine ⟨V,fun p hp=>⟨(hV p hp).1,(hV p hp).2.2⟩,?_⟩
    intro e he
    rcases hcover e he with hl|hr
    · exact Or.inl ((hV (lp e) (hE e he).1).2.1 hl)
    · exact Or.inr ((hV (rp e) (hE e he).2).2.1 hr)
  · rintro ⟨S,hS,hcover⟩
    exact ⟨S,fun p hp=>(hS p hp).1,hcover⟩
#print axioms maximal_menu_extension
#print axioms contact_menu_dominance
end Erdos287
