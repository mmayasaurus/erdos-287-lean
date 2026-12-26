import FrozenSpacing
import FrozenEnvelopeMass
open scoped BigOperators
namespace ConditionedHoles
/-- Extra marked sites D are frozen as retained or omitted. F includes
all omitted frozen sites; F0 contains the top-prime holes only. The
allowed optional sequence must avoid D and must cover every site
permitted by the frozen pattern. -/
theorem frozen_rows_allowed_gap {R : Type*} [DecidableEq R]
    (rows : Finset R) (mark : R→Finset ℕ) (F0 F D : Finset ℕ) (a b N : ℕ) (v : ℕ→ℕ)
    (hv : StrictMono v)
    (hV : ∀ i < N,allowed F a b (v i) ∧ v i∉D)
    (hcover : ∀ n,allowed F a b n → n∉D → ∃ i < N,v i=n)
    (hF0 : ∀ d∈F0,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (hF : F⊆F0∪D) (hD : D⊆rows.biUnion mark)
    (hsep : ∀ r∈rows,∀ u∈mark r,∀ t∈mark r,u < t → u+60*rows.card+2 < t) :
    ∀ i,i+1 < N → v (i+1)≤v i+60*(rows.card+1) := by
  intro i hi
  by_contra h
  have ha : a < v i+1 := by have hh := (hV i (by omega)).1.1;omega
  have hb : v i+1+60*(rows.card+1)≤b := by have hh := (hV (i+1) hi).1.2.1;omega
  obtain ⟨n,hn1,hn2,hnF,hfree⟩ := frozen_allowed_witness rows mark F0 a b (v i+1) hF0 hsep ha hb
  have hnD : n∉D ∧ n-1∉D ∧ n+1∉D := by
    constructor
    · intro h
      obtain ⟨r,hr,hm⟩ := Finset.mem_biUnion.mp (hD h)
      exact (hfree r hr n hm).2.1 rfl
    · constructor
      · intro h
        obtain ⟨r,hr,hm⟩ := Finset.mem_biUnion.mp (hD h)
        exact (hfree r hr (n-1) hm).1 rfl
      · intro h
        obtain ⟨r,hr,hm⟩ := Finset.mem_biUnion.mp (hD h)
        exact (hfree r hr (n+1) hm).2.2 rfl
  have hnF' : allowed F a b n := by
    refine ⟨hnF.1,hnF.2.1,?_,?_,?_⟩
    · intro h; exact (Finset.mem_union.mp (hF h)).elim hnF.2.2.1 hnD.1
    · intro h; exact (Finset.mem_union.mp (hF h)).elim hnF.2.2.2.1 hnD.2.1
    · intro h; exact (Finset.mem_union.mp (hF h)).elim hnF.2.2.2.2 hnD.2.2
  obtain ⟨j,hj,hje⟩ := hcover n hnF' hnD.1
  have hj1 : i < j := by
    by_contra hn
    have hh := hv.monotone (by omega : j ≤ i)
    omega
  have hj2 : j < i+1 := by
    by_contra hn
    have hh := hv.monotone (by omega : i+1 ≤ j)
    omega
  omega
#print axioms frozen_rows_allowed_gap

/-- Fixed marked row weights stay exactly unchanged throughout
a conditioned interpolation family. -/
theorem frozen_rows_preserve {G : Type*} [AddCommGroup G] [DecidableEq G]
    (F D : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ) (w : ℕ→G)
    (hV : ∀ i < N,allowed F a b (v i) ∧ v i∉D)
    (hw : ∀ n∈Finset.Icc a b,w n≠0 → n∈D)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y) :
    (∑ n∈keep F a b v x,w n)=∑ n∈keep F a b v y,w n := by
  have hA : keep F a b v x⊆Finset.Icc a b := Finset.sdiff_subset
  have hB : keep F a b v y⊆Finset.Icc a b := Finset.sdiff_subset
  have hopt (z : Fin h→ℕ) (hz : feasible v N h z) : Disjoint D (optional v z) := by
    apply Finset.disjoint_left.mpr
    intro n hn hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact (hV _ (hz.1 i)).2 hn
  apply frozen_support_preserves _ _ _ D w hA hB hw
  ext n
  simp only [keep,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_union,not_or]
  constructor
  · rintro ⟨⟨ha,hF,ho⟩,hD⟩
    exact ⟨⟨ha,hF,fun hh=>(Finset.disjoint_left.mp (hopt y hy)) hD hh⟩,hD⟩
  · rintro ⟨⟨ha,hF,ho⟩,hD⟩
    exact ⟨⟨ha,hF,fun hh=>(Finset.disjoint_left.mp (hopt x hx)) hD hh⟩,hD⟩
#print axioms frozen_rows_preserve
end ConditionedHoles

namespace ConditionedHoles
/-- Simultaneous frozen constraints and mass bracketing, conditional
on a feasible frozen class whose own envelope brackets the target.
No claim is made that such a class exists. -/
theorem frozen_class_bracket {R : Type*} [DecidableEq R] {G : Type*}
    [AddCommGroup G] [DecidableEq G]
    (rows : Finset R) (mark : R→Finset ℕ) (F0 F D : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (w : R→ℕ→G) (hab : a≤b) (hv : StrictMono v)
    (hFgap : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F)
    (hV : ∀ i < N,allowed F a b (v i) ∧ v i∉D)
    (hcover : ∀ n,allowed F a b n → n∉D → ∃ i < N,v i=n)
    (hF0 : ∀ d∈F0,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (hF : F⊆F0∪D) (hD : D⊆rows.biUnion mark)
    (hsep : ∀ r∈rows,∀ u∈mark r,∀ t∈mark r,u < t → u+60*rows.card+2 < t)
    (hw : ∀ r∈rows,∀ n∈Finset.Icc a b,w r n≠0 → n∈D)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (T : ℚ) (hlo : (∑ n∈keep F a b v y,(1:ℚ)/n)≤T)
    (hhi : T≤∑ n∈keep F a b v x,(1:ℚ)/n) :
    ∃ z,feasible v N h z ∧ gapSafe (keep F a b v z) a b ∧
      (keep F a b v z).card=b-a+1-F.card-h ∧
      (∀ r∈rows,(∑ n∈keep F a b v z,w r n)=∑ n∈keep F a b v x,w r n) ∧
      0≤T-(∑ n∈keep F a b v z,(1:ℚ)/n) ∧
      T-(∑ n∈keep F a b v z,(1:ℚ)/n)≤((60*(rows.card+1):ℕ):ℚ)/((a+1:ℕ):ℚ)^2 := by
  let C := (∑ n∈Finset.Icc a b,(1:ℚ)/n)-(∑ n∈F,(1:ℚ)/n)
  have hV' : ∀ i < N,allowed F a b (v i) := fun i hi=>(hV i hi).1
  rw [(keep_mass_card F a b N h v hab hv hFgap hV' y hy).2] at hlo
  rw [(keep_mass_card F a b N h v hab hv hFgap hV' x hx).2] at hhi
  have hmin : ∀ i < N,a+1≤v i := fun i hi=>(hV' i hi).1
  have hstep := frozen_rows_allowed_gap rows mark F0 F D a b N v hv hV hcover hF0 hF hD hsep
  obtain ⟨z,hz,hlo,hhi⟩ := connected_mass_bracket v N h (a+1) (60*(rows.card+1)) C T hv (by omega) hmin hstep x y hx hy hlo hhi
  obtain ⟨hgap,_⟩ := keep_valid F a b N h v hab hv hFgap hV' z hz
  obtain ⟨hc,hm⟩ := keep_mass_card F a b N h v hab hv hFgap hV' z hz
  refine ⟨z,hz,hgap,hc,?_,?_,?_⟩
  · intro r hr
    exact frozen_rows_preserve F D a b N h v (w r) hV (hw r hr) z x hz hx
  · rwa [hm]
  · rw [hm,pow_two]; exact hhi
#print axioms frozen_class_bracket
end ConditionedHoles
