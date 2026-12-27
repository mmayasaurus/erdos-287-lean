import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
/-- A sparse set of forced holes and forced retentions cannot impose
large mass costs by geometry alone. The minimal construction starts
from the even pattern, restores both endpoints and forced neighbors. -/
theorem forced_unary_geometry (a b:ℕ) (F G:Finset ℕ)
    (hab:a≤b) (hF:F⊆Finset.Icc a b) (hG:G⊆Finset.Icc a b)
    (hdis:Disjoint F G) (ha:a∉F) (hb:b∉F)
    (hi:∀ d∈F,d+1∉F) (w:ℕ→ℚ) (c:ℚ)
    (hw:∀ d∈Finset.Icc a b,0≤w d ∧ w d≤c) (hc:0≤c) :
    ∃ L U:Finset ℕ,L⊆U ∧ U=Finset.Icc a b\F ∧ G⊆L ∧
      gapSafe L a b ∧ gapSafe U a b ∧
      L.card≤((Finset.Icc a b).filter (fun d=>d%2=0)).card+2*F.card+G.card+2 ∧
      (∑ d∈L,w d)≤(∑ d∈((Finset.Icc a b).filter (fun d=>d%2=0)),w d)+((2*F.card+G.card+2:ℕ):ℚ)*c ∧
      (∑ d∈Finset.Icc a b,w d)≤(∑ d∈U,w d)+(F.card:ℚ)*c := by
  classical
  let I:=Finset.Icc a b
  let E:=I.filter (fun d=>d%2=0)
  let N:=F.image (fun d=>d-1) ∪ F.image (fun d=>d+1)
  let U:=I\F
  let L:=((E∪N∪G∪{a,b})∩I)\F
  have hL:L⊆U:=fun d hd=>Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hd).1).2,(Finset.mem_sdiff.mp hd).2⟩
  have hmem:∀ d∈I,d∉F→d∈E∨d∈N∨d∈G∨d=a∨d=b→d∈L:=by
    intro d hd hn hm
    simp only [L,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hg:gapSafe L a b:=by
    refine ⟨hmem a (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩) ha (by tauto),hmem b (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩) hb (by tauto),?_⟩
    intro d hd hdb
    have hdI:d∈I:=Finset.mem_Icc.mpr ⟨hd,by omega⟩
    have heI:d+1∈I:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    by_cases hpar:d%2=0
    · by_cases hf:d∈F
      · right
        apply hmem _ heI (hi d hf)
        exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hf,rfl⟩)))
      · left
        exact hmem _ hdI hf (Or.inl (Finset.mem_filter.mpr ⟨hdI,hpar⟩))
    · by_cases hf:d+1∈F
      · left
        apply hmem _ hdI (fun hh=>hi d hh hf)
        exact Or.inr (Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d+1,hf,by omega⟩)))
      · right
        exact hmem _ heI hf (Or.inl (Finset.mem_filter.mpr ⟨heI,by omega⟩))
  have hgU:gapSafe U a b:=⟨hL hg.1,hL hg.2.1,fun d hd hdb=> (hg.2.2 d hd hdb).imp (fun hh=>hL hh) (fun hh=>hL hh)⟩
  have hGc:G⊆L:=by
    intro d hd
    exact hmem _ (hG hd) (fun hf=>Finset.disjoint_left.mp hdis hf hd) (by tauto)
  refine ⟨L,U,hL,rfl,hGc,hg,hgU,?_⟩
  have hN:N.card≤2*F.card:=by
    have h1:=Finset.card_image_le (s:=F) (f:=fun d=>d-1)
    have h2:=Finset.card_image_le (s:=F) (f:=fun d=>d+1)
    have h3:=Finset.card_union_le (F.image (fun d=>d-1)) (F.image (fun d=>d+1))
    dsimp [N]
    omega
  have h1: L⊆E∪N∪G∪{a,b}:=fun d hd=>(Finset.mem_inter.mp (Finset.mem_sdiff.mp hd).1).1
  have h2:=Finset.card_le_card h1
  have h3:=Finset.card_union_le E N
  have h4:=Finset.card_union_le (E∪N) G
  have h5:=Finset.card_union_le (E∪N∪G) ({a,b}:Finset ℕ)
  have h6:({a,b}:Finset ℕ).card≤2:=by
    exact (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨by change L.card≤E.card+2*F.card+G.card+2; omega,?_,?_⟩
  · have hdif:L\E⊆N∪G∪{a,b}:=by
      intro d hd
      have he:=h1 (Finset.mem_sdiff.mp hd).1
      have hn: d∉E:=(Finset.mem_sdiff.mp hd).2
      simp only [Finset.mem_union] at he ⊢
      tauto
    have hdc:=Finset.card_le_card hdif
    have hH:=Finset.card_union_le N G
    have hH':=Finset.card_union_le (N∪G) ({a,b}:Finset ℕ)
    have hcard:(L\E).card≤2*F.card+G.card+2:=by omega
    have hpart := Finset.sum_sdiff (f:=w) (Finset.inter_subset_left : L∩E⊆L)
    have heq:L\(L∩E)=L\E:=by ext d; simp
    rw [heq] at hpart
    have he:∑ d∈L∩E,w d≤∑ d∈E,w d:=Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun d hd _=>(hw d (Finset.mem_filter.mp hd).1).1)
    have hc':∑ d∈L\E,w d≤((L\E).card:ℚ)*c:=by
      calc
        _≤∑ _d∈L\E,c:=Finset.sum_le_sum (fun d hd=>(hw d (Finset.mem_sdiff.mp (hL (Finset.mem_sdiff.mp hd).1)).1).2)
        _=_:=by simp
    have hcc:((L\E).card:ℚ)≤((2*F.card+G.card+2:ℕ):ℚ):=by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_right hcc hc]
  · have he:=Finset.sum_sdiff (f:=w) hF
    have hfc:∑ d∈F,w d≤(F.card:ℚ)*c:=by
      calc
        _≤∑ _d∈F,c:=Finset.sum_le_sum (fun d hd=>(hw d (hF hd)).2)
        _=_:=by simp
    change (∑ d∈I,w d)≤(∑ d∈I\F,w d)+(F.card:ℚ)*c
    linarith
#print axioms forced_unary_geometry
end Erdos287

