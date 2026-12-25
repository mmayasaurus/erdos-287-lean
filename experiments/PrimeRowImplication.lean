module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

abbrev Literal := ℕ×Bool
def litHolds (x : ℕ→Bool) (l : Literal) : Prop := x l.1=l.2
def litNeg (l : Literal) : Literal := (l.1,!l.2)
def impliesValid (x : ℕ→Bool) (e : Literal×Literal) : Prop :=
  litHolds x e.1→litHolds x e.2

def implicationWalk (E : Finset (Literal×Literal)) : Literal→List Literal→Prop
  | _,[]=>True
  | l,m::L=>(l,m)∈E∧implicationWalk E m L

def implicationEnd (l : Literal) : List Literal→Literal
  | []=>l
  | m::L=>implicationEnd m L

theorem implication_walk_sound (x : ℕ→Bool) (E : Finset (Literal×Literal))
    (hE : ∀ e∈E,impliesValid x e) (l : Literal) (L : List Literal)
    (h : implicationWalk E l L) (hl : litHolds x l) :
    litHolds x (implicationEnd l L) := by
  induction L generalizing l with
  | nil=>exact hl
  | cons m L ih=>
    obtain ⟨he,hr⟩ := h
    exact ih m hr (hE (l,m) he hl)

theorem implication_forced (x : ℕ→Bool) (E : Finset (Literal×Literal))
    (hE : ∀ e∈E,impliesValid x e) (l : Literal) (L : List Literal)
    (h : implicationWalk E l L) (he : implicationEnd l L=litNeg l) :
    litHolds x (litNeg l) := by
  by_cases hl : litHolds x l
  · have hh := implication_walk_sound x E hE l L h hl
    rwa [he] at hh
  · rcases l with ⟨i,b⟩
    unfold litHolds litNeg at *
    cases b <;> cases hx : x i <;> simp_all

theorem implication_contradiction (x : ℕ→Bool) (E : Finset (Literal×Literal))
    (hE : ∀ e∈E,impliesValid x e) (l : Literal) (L R : List Literal)
    (h1 : implicationWalk E l L) (h2 : implicationWalk E (litNeg l) R)
    (he1 : implicationEnd l L=litNeg l) (he2 : implicationEnd (litNeg l) R=l) :
    False := by
  have hh := implication_forced x E hE l L h1 he1
  have hh' := implication_walk_sound x E hE (litNeg l) R h2 hh
  rw [he2] at hh'
  rcases l with ⟨i,b⟩
  unfold litHolds litNeg at *
  cases b <;> simp_all

/-- Any impossible local pattern creates a certified implication.
The row is represented by its exact feasible selection-mask list. -/
def rowAgrees (x : ℕ→Bool) (S : Finset ℕ) (M : Finset ℕ) : Prop :=
  ∀ d∈S,x d=decide (d∈M)
def rowFeasible (x : ℕ→Bool) (S : Finset ℕ) (Masks : List (Finset ℕ)) : Prop :=
  ∃ M∈Masks,rowAgrees x S M

theorem row_pair_implication (x : ℕ→Bool) (S : Finset ℕ) (Masks : List (Finset ℕ))
    (i j : ℕ) (u v : Bool) (hi : i∈S) (hj : j∈S)
    (h : rowFeasible x S Masks)
    (hbad : ∀ M∈Masks,¬(decide (i∈M)=u∧decide (j∈M)=v)) :
    impliesValid x ((i,u),(j,!v)) := by
  obtain ⟨M,hm,ha⟩ := h
  intro hu
  change x i=u at hu
  change x j= !v
  have h1 := ha i hi
  have h2 := ha j hj
  have hnot : x j≠v := by
    intro hv
    exact hbad M hm ⟨h1.symm.trans hu,h2.symm.trans hv⟩
  cases v <;> cases hx : x j <;> simp_all

theorem gap_implication (x : ℕ→Bool) (i j : ℕ) (h : x i=true∨x j=true) :
    impliesValid x ((i,false),(j,true)) := by
  intro hi
  change x i=false at hi
  exact h.resolve_left (by simp [hi])

/-- The classical four-cofactor prime-5 row has no unary force, but
its pair projections force opposite inverse pairs to agree. -/
def prime5Masks : List (Finset ℕ) := [∅,{1,4},{2,3},{1,2,3,4}]

theorem prime5_mask_pairs (x : ℕ→Bool)
    (h : rowFeasible x {1,2,3,4} prime5Masks) : x 1=x 4∧x 2=x 3 := by
  obtain ⟨M,hm,ha⟩ := h
  have h1 := ha 1 (by decide)
  have h2 := ha 2 (by decide)
  have h3 := ha 3 (by decide)
  have h4 := ha 4 (by decide)
  simp [prime5Masks] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> simp_all

#print axioms implication_walk_sound
#print axioms implication_forced
#print axioms implication_contradiction
#print axioms row_pair_implication
#print axioms prime5_mask_pairs
end Erdos287

namespace Erdos287
/-- Concrete exact top-layer cancellation for p=5. The inverse
cofactors are 1,3,2,4 modulo five. -/
def row5Sum (M : Finset ℕ) : ℕ :=
  (if 1∈M then 1 else 0)+(if 2∈M then 3 else 0)+
  (if 3∈M then 2 else 0)+(if 4∈M then 4 else 0)

theorem row5_mask_exact (M : Finset ℕ) (hM : M⊆{1,2,3,4}) :
    row5Sum M%5=0 ↔ M∈prime5Masks := by
  have h : ∀ M∈({1,2,3,4}:Finset ℕ).powerset, row5Sum M%5=0 ↔ M∈prime5Masks := by decide +kernel
  exact h M (Finset.mem_powerset.mpr hM)

/-- If a row with a fixed assignment has no extension at one literal,
the opposite literal is forced. -/
theorem row_unary_forced (x : ℕ→Bool) (S : Finset ℕ) (Masks : List (Finset ℕ))
    (i : ℕ) (u : Bool) (hi : i∈S) (h : rowFeasible x S Masks)
    (hbad : ∀ M∈Masks,decide (i∈M)≠u) :
    x i= !u := by
  obtain ⟨M,hm,ha⟩ := h
  have hv := ha i hi
  have hh := hbad M hm
  cases u <;> cases hx : x i <;> simp_all

/-- Pair-row implication chains can force a bit without unary clauses.
The three clauses x∨y, ¬y∨z, ¬x∨¬z imply that x is false only
when the whole cycle says otherwise; here the explicit chain
¬x→y→z→x forces x true. -/
theorem implication_triangle_forcing (x : ℕ→Bool)
    (h1 : x 1=false→x 2=true)
    (h2 : x 2=true→x 3=true)
    (h3 : x 3=true→x 1=true) : x 1=true := by
  cases hx : x 1
  · have hh := h3 (h2 (h1 hx));simp_all
  · rfl

#print axioms row5_mask_exact
#print axioms row_unary_forced
#print axioms implication_triangle_forcing
end Erdos287

namespace Erdos287
/-- A nontrivial contradiction invisible to unary consistency:
two exact inverse-pair rows (four-site prime-five-shaped masks)
can impose opposite implications through gap contacts. -/
theorem prime5_shape_gap_chain (x : ℕ→Bool)
    (h : rowFeasible x {1,2,3,4} prime5Masks)
    (hgap : x 1=true∨x 4=true) : x 1=true∧x 4=true := by
  have hp := (prime5_mask_pairs x h).1
  rcases hgap with h1|h4
  · exact ⟨h1,hp.symm.trans h1⟩
  · exact ⟨hp.trans h4,h4⟩

/-- A complete Boolean implication certificate uses two paths and
only membership checks on their edges. -/
theorem implicationWalk_decidable_example :
    implicationWalk {((1,false),(2,true)),((2,true),(3,true)),((3,true),(1,true))}
      (1,false) [(2,true),(3,true),(1,true)] := by simp [implicationWalk]
#print axioms prime5_shape_gap_chain
#print axioms implicationWalk_decidable_example
end Erdos287
