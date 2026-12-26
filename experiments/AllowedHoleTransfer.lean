import ConditionedHoleMass
import IndependentGapGeometry
open scoped BigOperators
namespace ConditionedHoles

def allowed (F : Finset ℕ) (a b n : ℕ) : Prop :=
  a < n ∧ n < b ∧ n∉F ∧ n-1∉F ∧ n+1∉F

def optional {h : ℕ} (v : ℕ→ℕ) (x : Fin h→ℕ) : Finset ℕ :=
  Finset.univ.image (fun i=>v (x i))

def keep {h : ℕ} (F : Finset ℕ) (a b : ℕ) (v : ℕ→ℕ) (x : Fin h→ℕ) : Finset ℕ :=
  Finset.Icc a b \ (F∪optional v x)

/-- The index model transfers to actual gap-valid denominator sets and
preserves every forced omission. -/
theorem keep_valid (F : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (hab : a≤b) (hv : StrictMono v)
    (hF : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F)
    (hV : ∀ i < N,allowed F a b (v i))
    (x : Fin h→ℕ) (hx : feasible v N h x) :
    gapSafe (keep F a b v x) a b ∧ Disjoint F (keep F a b v x) := by
  classical
  have hopt : ∀ n∈optional v x, allowed F a b n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact hV _ (hx.1 i)
  have hno : ∀ n∈F∪optional v x,n+1∉F∪optional v x := by
    intro n hn hnn
    rcases Finset.mem_union.mp hn with h1|h1
    · rcases Finset.mem_union.mp hnn with h2|h2
      · exact (hF n h1).2.2 h2
      · have hh := hopt (n+1) h2
        exact hh.2.2.2.1 (by simpa using h1)
    · rcases Finset.mem_union.mp hnn with h2|h2
      · exact (hopt n h1).2.2.2.2 h2
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h1
        obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h2
        rcases lt_trichotomy i j with h|h|h
        · have hh := hx.2 i j h; omega
        · subst j; omega
        · have hh := hx.2 j i h; omega
  have hbetween : ∀ n∈F∪optional v x,a < n ∧ n < b := by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact ⟨(hF n h).1,(hF n h).2.1⟩
    · exact ⟨(hopt n h).1,(hopt n h).2.1⟩
  constructor
  · refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,?_⟩,?_⟩
    · intro h; have := (hbetween a h).1; omega
    · intro h; have := (hbetween b h).2; omega
    · intro i hi hj
      by_cases he:i∈F∪optional v x
      · right
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hno i he⟩
      · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,by omega⟩,he⟩
  · exact Finset.disjoint_left.mpr (fun n hn hk=>(Finset.mem_sdiff.mp hk).2 (Finset.mem_union_left _ hn))
#print axioms keep_valid

theorem keep_mass_card (F : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (hab : a≤b) (hv : StrictMono v)
    (hF : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F)
    (hV : ∀ i < N,allowed F a b (v i))
    (x : Fin h→ℕ) (hx : feasible v N h x) :
    (keep F a b v x).card=b-a+1-F.card-h ∧
    (∑ n∈keep F a b v x,(1:ℚ)/n)=mass v ((∑ n∈Finset.Icc a b,(1:ℚ)/n)-(∑ n∈F,(1:ℚ)/n)) x := by
  classical
  have hopt : ∀ n∈optional v x,allowed F a b n := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
    exact hV _ (hx.1 i)
  have hdis : Disjoint F (optional v x) :=
    Finset.disjoint_left.mpr (fun n hn hm=>(hopt n hm).2.2.1 hn)
  have hsub : F∪optional v x⊆Finset.Icc a b := by
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · exact Finset.mem_Icc.mpr ⟨(hF n h).1.le,(hF n h).2.1.le⟩
    · exact Finset.mem_Icc.mpr ⟨(hopt n h).1.le,(hopt n h).2.1.le⟩
  have hinj : Function.Injective (fun i : Fin h=>v (x i)) :=
    hv.injective.comp (feasible_mono v N h hv x hx).injective
  have he : (optional v x).card=h := by simp [optional,Finset.card_image_of_injective _ hinj]
  constructor
  · unfold keep
    rw [Finset.card_sdiff_of_subset hsub,Finset.card_union_of_disjoint hdis,he,Nat.card_Icc]
    omega
  · have hs := Finset.sum_sdiff (f:=fun n : ℕ=>(1:ℚ)/n) hsub
    rw [Finset.sum_union hdis] at hs
    have ho : (∑ n∈optional v x,(1:ℚ)/n)=∑ i,(1:ℚ)/v (x i) := by
      unfold optional
      rw [Finset.sum_image (fun _ _ _ _ he=>hinj he)]
    rw [ho] at hs
    unfold keep mass
    linarith
#print axioms keep_mass_card
end ConditionedHoles
