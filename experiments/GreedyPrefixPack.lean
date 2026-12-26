import Mathlib.Tactic
open scoped BigOperators
namespace GreedyPrefixPack

def pack (U : Finset ℕ) (h : ℕ) (x : Fin h→ℕ) : Prop :=
  (∀ i,x i∈U) ∧ ∀ i j,i < j → x i+2≤x j

theorem pack_strict (U : Finset ℕ) (h : ℕ) (x : Fin h→ℕ) (hx : pack U h x) :
    StrictMono x := fun i j hij=>by have := hx.2 i j hij;omega

/-- Merge the prefix of a shorter feasible pack into a longer pack.
Taking coordinatewise minima preserves all gap conditions, including
the transition to its unchanged suffix. -/
def merge {h k : ℕ} (x : Fin h→ℕ) (y : Fin k→ℕ) (i : Fin h) : ℕ :=
  if hi:i.val < k then min (x i) (y ⟨i.val,hi⟩) else x i

theorem merge_pack (U : Finset ℕ) (h k : ℕ) (x : Fin h→ℕ) (y : Fin k→ℕ)
    (hx : pack U h x) (hy : pack U k y) :
    pack U h (merge x y) := by
  constructor
  · intro i
    unfold merge
    split
    · rcases min_choice (x i) (y ⟨i.val,‹i.val < k›⟩) with hh|hh
      · rw [hh]; exact hx.1 i
      · rw [hh]; exact hy.1 _
    · exact hx.1 i
  · intro i j hij
    have hval : i.val < j.val := hij
    by_cases hj:j.val < k
    · have hi : i.val < k := by omega
      simp only [merge,dif_pos hi,dif_pos hj]
      rcases le_total (x j) (y ⟨j.val,hj⟩) with hh|hh
      · rw [min_eq_left hh]
        have h := hx.2 i j hij
        have := min_le_left (x i) (y ⟨i.val,hi⟩)
        omega
      · rw [min_eq_right hh]
        have h := hy.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
        have := min_le_right (x i) (y ⟨i.val,hi⟩)
        omega
    · have hle : merge x y i≤x i := by unfold merge; split <;> simp
      have hh := hx.2 i j hij
      have he : merge x y j=x j := by simp [merge,hj]
      rw [he]
      omega

theorem min_pack_exists (U : Finset ℕ) (h : ℕ) (hfeas : ∃ x,pack U h x) :
    ∃ g : Fin h→ℕ,pack U h g ∧ ∀ k (y : Fin k→ℕ),pack U k y →
      ∀ i : Fin h,∀ hi : i.val < k,g i≤y ⟨i.val,hi⟩ := by
  classical
  let P : ℕ→Prop := fun n=>∃ x : Fin h→ℕ,pack U h x ∧ (∑ i,x i)=n
  have hex : ∃ n,P n := by obtain ⟨x,hx⟩ := hfeas; exact ⟨_,x,hx,rfl⟩
  obtain ⟨g,hg,hs⟩ := Nat.find_spec hex
  refine ⟨g,hg,?_⟩
  intro k y hy i hi
  by_contra hn
  let z := merge g y
  have hz := merge_pack U h k g y hg hy
  have hle : ∀ j,z j≤g j := by intro j; unfold z merge; split <;> simp
  have hlt : z i < g i := by dsimp [z,merge]; rw [dif_pos hi,min_eq_right (by omega)];omega
  have hsum : (∑ j,z j)<∑ j,g j := Finset.sum_lt_sum (fun j _=>hle j) ⟨i,Finset.mem_univ _,hlt⟩
  have hh := Nat.find_min' hex (show P (∑ j,z j) from ⟨z,hz,rfl⟩)
  omega
#print axioms min_pack_exists

def sites {h : ℕ} (x : Fin h→ℕ) : Finset ℕ := Finset.univ.image x

theorem pack_sites_card (U : Finset ℕ) (h : ℕ) (x : Fin h→ℕ) (hx : pack U h x) :
    (sites x).card=h := by
  simp [sites,Finset.card_image_of_injective _ (pack_strict U h x hx).injective]

theorem pack_sites_subset (U : Finset ℕ) (h : ℕ) (x : Fin h→ℕ) (hx : pack U h x) :
    sites x⊆U := by
  intro n hn
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hn
  exact hx.1 i

theorem pack_sites_independent (U : Finset ℕ) (h : ℕ) (x : Fin h→ℕ) (hx : pack U h x) :
    ∀ n∈sites x,n+1∉sites x := by
  intro n hn hj
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hn
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hj
  rcases lt_trichotomy i j with h|h|h
  · have := hx.2 i j h;omega
  · subst j;omega
  · have := hx.2 j i h;omega

/-- Enumerate any nonadjacent finite set in increasing order. -/
theorem independent_pack (U S : Finset ℕ) (hsub : S⊆U)
    (hind : ∀ n∈S,n+1∉S) :
    ∃ x : Fin S.card→ℕ,pack U S.card x ∧ sites x=S := by
  classical
  let f := S.orderEmbOfFin rfl
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i; exact hsub (S.orderEmbOfFin_mem rfl i)
  · intro i j hij
    have hi := S.orderEmbOfFin_mem rfl i
    have hj := S.orderEmbOfFin_mem rfl j
    have hh := f.strictMono hij
    by_contra hn
    have he : f i+1=f j := by omega
    exact hind _ hi (by rwa [he])
  · exact Finset.coe_injective (by simp [sites,f,Finset.range_orderEmbOfFin])
#print axioms independent_pack
end GreedyPrefixPack
