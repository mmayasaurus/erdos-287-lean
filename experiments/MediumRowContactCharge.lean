import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- A hole can block at most two sites in the entire repair region.
Count actual contacts rather than testing against every potential
short cofactor. -/
theorem blocked_sites_card (P H:Finset ℕ)
    (hpos:∀ d∈P,0<d):
    (P.filter (fun d=>d-1∈H∨d+1∈H)).card≤2*H.card := by
  classical
  let L:=P.filter (fun d=>d-1∈H)
  let R:=P.filter (fun d=>d+1∈H)
  have hL:L.card≤H.card:=by
    have himg:L.image (fun d=>d-1)⊆H:=by
      intro x hx
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hd).2
    have hi:Set.InjOn (fun d:ℕ=>d-1) L:=by
      intro x hx y hy he
      have hx0:=hpos x (Finset.mem_filter.mp hx).1
      have hy0:=hpos y (Finset.mem_filter.mp hy).1
      change x-1=y-1 at he
      omega
    have h:=Finset.card_le_card himg
    rwa [Finset.card_image_of_injOn hi] at h
  have hR:R.card≤H.card:=by
    have himg:R.image (fun d=>d+1)⊆H:=by
      intro x hx
      obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hd).2
    have hi:Set.InjOn (fun d:ℕ=>d+1) R:=by intro x hx y hy he;change x+1=y+1 at he;omega
    have h:=Finset.card_le_card himg
    rwa [Finset.card_image_of_injOn hi] at h
  have he:P.filter (fun d=>d-1∈H∨d+1∈H)=L∪R:=by ext d;simp [L,R];tauto
  rw [he]
  exact (Finset.card_union_le L R).trans (by omega)

/-- With disjoint actual row pools, the aggregate number of lost
sites is bounded by twice the hole count, regardless of how
the holes interact or how many rows they might arithmetically affect. -/
theorem aggregate_row_contact_charge {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:ι→Finset ℕ) (H:Finset ℕ)
    (hpos:∀ i∈I,∀ d∈P i,0<d)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (P i) (P j)):
    ∑ i∈I,((P i).filter (fun d=>d-1∈H∨d+1∈H)).card≤2*H.card := by
  classical
  let F:=I.biUnion P
  let B:=fun i=> (P i).filter (fun d=>d-1∈H∨d+1∈H)
  have he:I.biUnion B=F.filter (fun d=>d-1∈H∨d+1∈H):=by
    ext d
    simp [F,B]
    constructor
    · rintro ⟨i,hi,hd,h⟩;exact ⟨⟨i,hi,hd⟩,h⟩
    · rintro ⟨⟨i,hi,hd⟩,h⟩;exact ⟨i,hi,hd,h⟩
  have hdis':∀ i∈I,∀ j∈I,i≠j→Disjoint (B i) (B j):=by
    intro i hi j hj hne
    exact (hdis i hi j hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum:(I.biUnion B).card=∑ i∈I,(B i).card:=Finset.card_biUnion hdis'
  rw [←hsum,he]
  apply blocked_sites_card F H
  intro d hd
  obtain ⟨i,hi,hd⟩:=Finset.mem_biUnion.mp hd
  exact hpos i hi d hd

/-- A row losing at least one fraction 1/D of its usable candidates
can be charged to those contacts with its full pool size. This
bounds the total mass of bad rows, not just the number of rows. -/
theorem heavy_blocked_row_budget {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (P:ι→Finset ℕ) (H:Finset ℕ) (D:ℕ)
    (hpos:∀ i∈I,∀ d∈P i,0<d)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (P i) (P j))
    (R:Finset ι) (hR:R⊆I)
    (hbad:∀ i∈R,(P i).card≤D*((P i).filter (fun d=>d-1∈H∨d+1∈H)).card):
    ∑ i∈R,(P i).card≤2*D*H.card := by
  have hh:=aggregate_row_contact_charge R P H (fun i hi=>hpos i (hR hi)) (fun i hi j hj=>hdis i (hR hi) j (hR hj))
  calc
    _≤∑ i∈R,D*((P i).filter (fun d=>d-1∈H∨d+1∈H)).card:=Finset.sum_le_sum hbad
    _=D*∑ i∈R,((P i).filter (fun d=>d-1∈H∨d+1∈H)).card:=by rw [Finset.mul_sum]
    _≤D*(2*H.card):=Nat.mul_le_mul_left D hh
    _=_:=by ring

#print axioms blocked_sites_card
#print axioms aggregate_row_contact_charge
#print axioms heavy_blocked_row_budget
end Erdos287
