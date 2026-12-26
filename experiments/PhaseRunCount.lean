import QuantitativePhaseBlocks
import SafeDensity
open scoped BigOperators

/-- A run starts with two chosen consecutive sites preceded by an omitted site. -/
def unitRunStarts (S : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (a+1) b).filter fun i=>i ∈ S ∧ i+1 ∈ S ∧ i-1∉S

theorem opposite_holes_force_run (S : Finset ℕ) (a b : ℕ)
    (hgap : ∀ i, a ≤ i → i < b → i ∈ S ∨ i+1 ∈ S)
    (ha : a∉S) (hb : b∉S) (hpar : (b-a)%2=1) :
    ∃ i, a < i ∧ i+1 < b ∧ i ∈ S ∧ i+1 ∈ S ∧ i-1∉S := by
  classical
  have hex := opposite_holes_force_unit S a b hgap ha hb hpar
  let i := Nat.find hex
  obtain ⟨h1,h2,h3,h4⟩ := Nat.find_spec hex
  change a ≤ i at h1
  change i < b at h2
  change i ∈ S at h3
  change i+1 ∈ S at h4
  have hlt : a < i := by by_contra hn; exact ha (by rwa [show a=i by omega])
  have hlt' : i+1 < b := by by_contra hn; exact hb (by rwa [show b=i+1 by omega])
  refine ⟨i,hlt,hlt',h3,h4,?_⟩
  intro hj
  have hbad := Nat.find_min' hex ⟨show a ≤ i-1 by omega,show i-1 < b by omega,hj,
    show i-1+1∈S by simpa [show i-1+1=i by omega] using h3⟩
  change i ≤ i-1 at hbad
  omega
#print axioms opposite_holes_force_run

theorem opposite_block_run_count (S : Finset ℕ) (a b : ℕ)
    (hgap : ∀ i, a ≤ i → i < b → i ∈ S ∨ i+1 ∈ S)
    (T : Finset (ℕ×ℕ))
    (hT : ∀ z∈T,a≤z.1 ∧ z.1 < z.2 ∧ z.2≤b ∧ z.1∉S ∧ z.2∉S ∧ (z.2-z.1)%2=1)
    (hd : ∀ x∈T,∀ y∈T,x≠y → x.2≤y.1 ∨ y.2≤x.1) :
    T.card≤(unitRunStarts S a b).card := by
  classical
  have hex : ∀ z : ↥T,∃ i,z.val.1 < i ∧ i+1 < z.val.2 ∧ i ∈ S ∧ i+1 ∈ S ∧ i-1∉S := by
    intro z
    obtain ⟨ha,hab,hb,hn1,hn2,hp⟩ := hT z.val z.property
    exact opposite_holes_force_run S z.val.1 z.val.2
      (fun i hi hj=>hgap i (ha.trans hi) (hj.trans_le hb)) hn1 hn2 hp
  choose f hf using hex
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hn
    have hsep := hd x.val x.property y.val y.property hn
    obtain ⟨ha,hb,_,_,_⟩ := hf x
    obtain ⟨hc,hd,_,_,_⟩ := hf y
    omega
  have hsub : (Finset.univ.image f)⊆unitRunStarts S a b := by
    intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨ha,hab,hb,_,_,_⟩ := hT z.val z.property
    obtain ⟨h1,h2,h3,h4,h5⟩ := hf z
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h3,h4,h5⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_coe] at hh
  exact hh
#print axioms opposite_block_run_count

/-- Every good block has two distinct holes, so both ends of the
gap-feasible cardinality interval are constrained. -/
theorem opposite_block_hole_count (S : Finset ℕ) (a b : ℕ)
    (T : Finset (ℕ×ℕ))
    (hT : ∀ z∈T,a≤z.1 ∧ z.1 < z.2 ∧ z.2≤b ∧ z.1∉S ∧ z.2∉S)
    (hd : ∀ x∈T,∀ y∈T,x≠y → x.2 < y.1 ∨ y.2 < x.1) :
    2*T.card≤(holes S a b).card := by
  classical
  let f : (ℕ×ℕ)×Bool→ℕ := fun z=>if z.2 then z.1.1 else z.1.2
  let A := T ×ˢ (Finset.univ : Finset Bool)
  have hsub : A.image f⊆holes S a b := by
    intro n hn
    obtain ⟨⟨z,c⟩,hz,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h1,h2,h3,h4,h5⟩ := hT z (Finset.mem_product.mp hz).1
    cases c <;> simp [f,holes,h1,h3,h4,h5,show a≤z.2 by omega,show z.1≤b by omega]
  have hinj : Set.InjOn f ↑A := by
    intro x hx y hy he
    obtain ⟨hxT,_⟩ := Finset.mem_product.mp (show x∈A from hx)
    obtain ⟨hyT,_⟩ := Finset.mem_product.mp (show y∈A from hy)
    obtain ⟨_,hxord,_,_,_⟩ := hT x.1 hxT
    obtain ⟨_,hyord,_,_,_⟩ := hT y.1 hyT
    have hxy : x.1=y.1 := by
      by_contra hn
      have hsep := hd x.1 hxT y.1 hyT hn
      rcases x with ⟨x,c⟩
      rcases y with ⟨y,d⟩
      cases c <;> cases d <;> simp [f] at he hxord hyord hsep <;> omega
    apply Prod.ext hxy
    rcases x with ⟨x,c⟩
    rcases y with ⟨y,d⟩
    change x=y at hxy
    subst y
    cases c <;> cases d <;> simp [f] at he hxord ⊢ <;> omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,Finset.card_product,Finset.card_univ] at hc
  simp at hc
  omega
#print axioms opposite_block_hole_count
