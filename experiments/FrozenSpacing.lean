import FrozenRowUnion
import PrimeAllowed42
open scoped BigOperators
namespace ConditionedHoles
/-- Each of r sparse rows can obstruct at most one of r+1 disjoint
three-site witnesses. At least one evenly spaced witness survives. -/
theorem sparse_marked_witness {R : Type*} [DecidableEq R]
    (rows : Finset R) (mark : R→Finset ℕ) (a : ℕ)
    (hsep : ∀ r∈rows,∀ x∈mark r,∀ y∈mark r,x < y → x+60*rows.card+2 < y) :
    ∃ i≤rows.card,∀ r∈rows,∀ d∈mark r,d≠a+60*i-1 ∧ d≠a+60*i ∧ d≠a+60*i+1 := by
  classical
  by_contra hn
  push_neg at hn
  have hw : ∀ i : Fin (rows.card+1),∃ r∈rows,∃ d∈mark r,
      d=a+60*i.val-1 ∨ d=a+60*i.val ∨ d=a+60*i.val+1 := by
    intro i
    obtain ⟨r,hr,d,hd,he⟩ := hn i.val (by have := i.isLt;omega)
    exact ⟨r,hr,d,hd,by tauto⟩
  choose r hr d hd he using hw
  let f : Fin (rows.card+1) → R := r
  have hi : Function.Injective f := by
    intro i j h
    by_contra hne
    have hrij : r i=r j := h
    have hii := i.isLt
    have hjj := j.isLt
    rcases lt_or_gt_of_ne hne with hij|hij
    · have hval : i.val < j.val := hij
      have h1 : d i < d j := by rcases he i with h|h|h <;> rcases he j with h'|h'|h' <;> omega
      have h2 := hsep (r i) (hr i) (d i) (hd i) (d j) (by rw [hrij];exact hd j) h1
      rcases he i with h|h|h <;> rcases he j with h'|h'|h' <;> omega
    · have hval : j.val < i.val := hij
      have h1 : d j < d i := by rcases he i with h|h|h <;> rcases he j with h'|h'|h' <;> omega
      have h2 := hsep (r j) (hr j) (d j) (hd j) (d i) (by rw [←hrij];exact hd i) h1
      rcases he i with h|h|h <;> rcases he j with h'|h'|h' <;> omega
  have hsub : Finset.univ.image f⊆rows := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact hr i
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at hc
  omega
#print axioms sparse_marked_witness

/-- A fixed family of sufficiently spaced frozen rows leaves an
eligible hole site in each interval of length 60(r+1), regardless of
which marked sites have been frozen as retained or omitted. -/
theorem frozen_allowed_witness {R : Type*} [DecidableEq R]
    (rows : Finset R) (mark : R→Finset ℕ) (F : Finset ℕ)
    (a b x : ℕ)
    (hF : ∀ d∈F,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (hsep : ∀ r∈rows,∀ u∈mark r,∀ v∈mark r,u < v → u+60*rows.card+2 < v)
    (hxa : a < x) (hxb : x+60*(rows.card+1)≤b) :
    ∃ n,x≤n ∧ n < x+60*(rows.card+1) ∧ allowed F a b n ∧
      ∀ r∈rows,∀ d∈mark r,d≠n-1 ∧ d≠n ∧ d≠n+1 := by
  let y := x+(64-x%60)%60
  have hy : x≤y ∧ y < x+60 ∧ y%60=4 := by dsimp [y];omega
  obtain ⟨i,hi,hfree⟩ := sparse_marked_witness rows mark y hsep
  let n := y+60*i
  have hmod : n%60=4 := by dsimp [n];omega
  have hsafe : safe60 n := Or.inl hmod
  have hna : a < n := by dsimp [n];omega
  have hnb : n < b := by dsimp [n];omega
  refine ⟨n,by dsimp [n];omega,by dsimp [n];omega,safe60_allowed F a b n hF hsafe hna hnb,?_⟩
  exact hfree
#print axioms frozen_allowed_witness
end ConditionedHoles
