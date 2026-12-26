import ConditionedConnectivity
open scoped BigOperators
namespace ConditionedHoles

/-- A label for each maximal consecutive equal-weight run.
An arbitrary run numbering suffices, provided equality of adjacent
labels is precisely equality of adjacent arithmetic weights. -/
def rowWeight {h : ℕ} {G : Type*} [AddCommGroup G] (w : ℕ→G) (x : Fin h→ℕ) : G :=
  ∑ i,w (x i)

theorem slide_weight_iff {G : Type*} [AddCommGroup G]
    (h : ℕ) (w : ℕ→G) (x : Fin h→ℕ) (i : Fin h) :
    rowWeight w (Function.update x i (x i-1))=rowWeight w x ↔ w (x i-1)=w (x i) := by
  classical
  let z := Function.update x i (x i-1)
  have hsum : (∑ j∈Finset.univ.erase i,w (z j))=∑ j∈Finset.univ.erase i,w (x j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [z,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 := Finset.sum_erase_add (s:=Finset.univ) (fun j=>w (z j)) (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add (s:=Finset.univ) (fun j=>w (x j)) (Finset.mem_univ i)
  have hzi : z i=x i-1 := by simp [z]
  rw [hsum,hzi] at h1
  change (∑ j,w (z j))=∑ j,w (x j) ↔ _
  rw [←h1,←h2,add_right_inj]
#print axioms slide_weight_iff

def residueSlide {h : ℕ} {G : Type*} [AddCommGroup G]
    (v : ℕ→ℕ) (N : ℕ) (w : ℕ→G) (x y : Fin h→ℕ) : Prop :=
  adjacentSlide v N x y ∧ rowWeight w x=rowWeight w y

/-- Any residue-preserving single slide preserves each ordered
coordinate's run label, hence also every run occupancy count. -/
theorem residue_slide_label {G : Type*} [AddCommGroup G]
    (v : ℕ→ℕ) (N h : ℕ) (w : ℕ→G) (L : ℕ→ℕ)
    (hL : ∀ k,0 < k → (w (k-1)=w k ↔ L (k-1)=L k))
    (x y : Fin h→ℕ) (hs : residueSlide v N w x y) :
    ∀ j,L (x j)=L (y j) := by
  classical
  rcases hs.1.2.2 with hh|hh
  · obtain ⟨i,hi,rfl⟩ := hh
    have hw := (slide_weight_iff h w x i).mp hs.2.symm
    intro j
    by_cases he:j=i
    · subst j; simp; exact ((hL (x i) (by omega)).mp hw).symm
    · simp [Function.update_of_ne he]
  · obtain ⟨i,hi,rfl⟩ := hh
    have hw := (slide_weight_iff h w y i).mp hs.2
    intro j
    by_cases he:j=i
    · subst j; simp; exact (hL (y i) (by omega)).mp hw
    · simp [Function.update_of_ne he]

theorem residue_path_label {G : Type*} [AddCommGroup G]
    (v : ℕ→ℕ) (N h : ℕ) (w : ℕ→G) (L : ℕ→ℕ)
    (hL : ∀ k,0 < k → (w (k-1)=w k ↔ L (k-1)=L k))
    (x y : Fin h→ℕ)
    (hs : Relation.ReflTransGen (residueSlide v N w) x y) :
    ∀ j,L (x j)=L (y j) := by
  induction hs with
  | refl => intro j; rfl
  | tail hr hs ih =>
    intro j
    exact (ih j).trans (residue_slide_label v N h w L hL _ _ hs j)
#print axioms residue_path_label

/-- Equal ordered run labels are sufficient for connectivity. The
nondecreasing label map makes every intervening allowed-site label
identical. This is an exact description of single-slide components. -/
theorem residue_left_reachable {G : Type*} [AddCommGroup G]
    (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v) (w : ℕ→G) (L : ℕ→ℕ)
    (hLm : Monotone L)
    (hL : ∀ k,0 < k → (w (k-1)=w k ↔ L (k-1)=L k))
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (hle : ∀ i,y i≤x i) (hlabel : ∀ i,L (x i)=L (y i)) :
    Relation.ReflTransGen (residueSlide v N w) x y := by
  classical
  by_cases he:x=y
  · subst y; exact Relation.ReflTransGen.refl
  let A := (Finset.univ : Finset (Fin h)).filter (fun i=>y i < x i)
  have hA : A.Nonempty := by
    by_contra hn
    apply he
    funext i
    have hno : i∉A := fun hi=>hn ⟨i,hi⟩
    simp [A] at hno
    exact le_antisymm hno (hle i)
  let i := A.min' hA
  have hi : y i < x i := (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
  have hpre : ∀ j < i,x j=y j := by
    intro j hj
    by_contra hn
    have hh : y j < x j := lt_of_le_of_ne (hle j) (Ne.symm hn)
    have hmem : j∈A := by simp [A,hh]
    exact (not_le_of_gt hj) (Finset.min'_le A j hmem)
  let z := Function.update x i (x i-1)
  have hz := left_slide v N h hv x y hx hy i hi hpre
  have hzy : ∀ j,y j≤z j := by
    intro j
    by_cases he:j=i
    · subst j; simp [z];omega
    · simpa [z,Function.update_of_ne he] using hle j
  have hlabeli : L (x i-1)=L (x i) := by
    have hh1 := hLm (show y i≤x i-1 by omega)
    have hh2 := hLm (show x i-1≤x i by omega)
    have hh3 := hlabel i
    omega
  have hlabelz : ∀ j,L (z j)=L (y j) := by
    intro j
    by_cases he:j=i
    · subst j; simp [z,hlabeli,hlabel]
    · simpa [z,Function.update_of_ne he] using hlabel j
  have hsum : indexSum z < indexSum x := by
    have h1 : (∑ j∈(Finset.univ.erase i),z j)=∑ j∈(Finset.univ.erase i),x j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [z,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have h2 := Finset.sum_erase_add (s:=Finset.univ) z (Finset.mem_univ i)
    have h3 := Finset.sum_erase_add (s:=Finset.univ) x (Finset.mem_univ i)
    have h4 : z i=x i-1 := by simp [z]
    unfold indexSum
    omega
  have hstep : residueSlide v N w x z := ⟨⟨hx,hz,Or.inl ⟨i,by omega,rfl⟩⟩,
    ((slide_weight_iff h w x i).mpr ((hL (x i) (by omega)).mpr hlabeli)).symm⟩
  have hr : Relation.ReflTransGen (residueSlide v N w) x z := Relation.ReflTransGen.single hstep
  exact hr.trans (residue_left_reachable v N h hv w L hLm hL z y hz hy hzy hlabelz)
termination_by indexSum x
#print axioms residue_left_reachable

theorem residue_components {G : Type*} [AddCommGroup G]
    (v : ℕ→ℕ) (N h : ℕ) (hv : StrictMono v) (w : ℕ→G) (L : ℕ→ℕ)
    (hLm : Monotone L)
    (hL : ∀ k,0 < k → (w (k-1)=w k ↔ L (k-1)=L k))
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y) :
    Relation.ReflTransGen (residueSlide v N w) x y ↔ ∀ i,L (x i)=L (y i) := by
  constructor
  · exact residue_path_label v N h w L hL x y
  · intro hl
    let z := fun i=>min (x i) (y i)
    have hz := min_feasible v N h hv x y hx hy
    have hz1 : ∀ i,L (x i)=L (z i) := by
      intro i
      dsimp [z]
      rcases le_total (x i) (y i) with hh|hh
      · rw [min_eq_left hh]
      · rw [min_eq_right hh,hl i]
    have hz2 : ∀ i,L (y i)=L (z i) := fun i=>(hl i).symm.trans (hz1 i)
    have h1 := residue_left_reachable v N h hv w L hLm hL x z hx hz (fun i=>min_le_left _ _) hz1
    have h2 := residue_left_reachable v N h hv w L hLm hL y z hy hz (fun i=>min_le_right _ _) hz2
    have rev : ∀ a b : Fin h→ℕ, Relation.ReflTransGen (residueSlide v N w) a b → Relation.ReflTransGen (residueSlide v N w) b a := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u t hr hs ih =>
        have hs' : residueSlide v N w t u := ⟨⟨hs.1.2.1,hs.1.1,hs.1.2.2.symm⟩,hs.2.symm⟩
        exact (Relation.ReflTransGen.single hs').trans ih
    exact h1.trans (rev y z h2)
#print axioms residue_components
end ConditionedHoles
