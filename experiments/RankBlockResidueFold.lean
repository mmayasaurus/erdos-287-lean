import ComplementaryRankPair
open scoped BigOperators
namespace Erdos287
/-- Sparse convolution of menu residues. Unlike binary subset DP,
each menu contributes exactly one weight. The state space is the
distinct attainable residues, not the Cartesian product. -/
def rankResidueFold (G:ℤ) : List (Finset ℤ)→Finset ℤ
  | []=>{0%G}
  | A::As=>(A×ˢrankResidueFold G As).image (fun z=>(z.1+z.2)%G)
def rankWeightChoices : List (Finset ℤ)→List ℤ→Prop
  | [],[]=>True
  | A::As,x::xs=>x∈A ∧ rankWeightChoices As xs
  | _,_=>False
theorem rank_residue_fold_complete (G:ℤ) (A:List (Finset ℤ)) (x:List ℤ)
    (hx:rankWeightChoices A x):(x.sum%G)∈rankResidueFold G A := by
  induction A generalizing x with
  | nil =>
    cases x with
    | nil => simp [rankResidueFold]
    | cons a as => simp [rankWeightChoices] at hx
  | cons a as ih =>
    cases x with
    | nil => simp [rankWeightChoices] at hx
    | cons b bs =>
      obtain ⟨hb,hs⟩:=hx
      have hh:=ih bs hs
      apply Finset.mem_image.mpr
      refine ⟨(b,bs.sum%G),Finset.mem_product.mpr ⟨hb,hh⟩,?_⟩
      simp [List.sum_cons,Int.add_emod]
theorem rank_residue_fold_sound (G:ℤ) (A:List (Finset ℤ)) (r:ℤ)
    (hr:r∈rankResidueFold G A):∃ x,rankWeightChoices A x ∧ x.sum%G=r := by
  induction A generalizing r with
  | nil =>
    have he:r=0%G:=by simpa [rankResidueFold] using hr
    exact ⟨[],trivial,by simp [he]⟩
  | cons a as ih =>
    obtain ⟨⟨b,c⟩,hmem,rfl⟩:=Finset.mem_image.mp hr
    obtain ⟨hb,hc⟩:=Finset.mem_product.mp hmem
    obtain ⟨xs,hxs,he⟩:=ih c hc
    exact ⟨b::xs,⟨hb,hxs⟩,by simp [List.sum_cons,←he,Int.add_emod]⟩
theorem rank_residue_fold_iff (G:ℤ) (A:List (Finset ℤ)) (r:ℤ):
    r∈rankResidueFold G A ↔ ∃ x,rankWeightChoices A x ∧ x.sum%G=r := by
  constructor
  · exact rank_residue_fold_sound G A r
  · rintro ⟨x,hx,rfl⟩
    exact rank_residue_fold_complete G A x hx
#print axioms rank_residue_fold_complete
#print axioms rank_residue_fold_iff
end Erdos287

