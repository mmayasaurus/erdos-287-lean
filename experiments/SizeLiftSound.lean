module
public import SizeClassLift
@[expose] public section
namespace Erdos287
theorem forall2_append {α β : Type*} {P : α→β→Prop}
    {a b : List α} {c d : List β} (h : List.Forall₂ P a c) (h' : List.Forall₂ P b d) :
    List.Forall₂ P (a++b) (c++d) := by
  induction h with
  | nil => exact h'
  | cons hx ht ih => exact .cons hx ih
theorem forall2_liftmap (p a b : Nat) (hab : a%p=b%p) (xs ys : List (Nat×Nat))
    (h : List.Forall₂ (fun x y : Nat×Nat=>x.1%p=y.1%p ∧ x.2=y.2) xs ys) :
    List.Forall₂ (fun x y : Nat×Nat=>x.1%p=y.1%p ∧ x.2=y.2)
      (xs.map (fun x=>(a+x.1,x.2+1))) (ys.map (fun x=>(b+x.1,x.2+1))) := by
  induction h with
  | nil => exact .nil
  | @cons x y xs ys hxy hs ih =>
    simp only [List.map_cons]
    apply List.Forall₂.cons _ ih
    obtain ⟨he,hn⟩:=hxy
    refine ⟨?_,by simp [hn]⟩
    change (a+x.1)%p=(b+y.1)%p
    rw [Nat.add_mod,hab,he,←Nat.add_mod]
/-- The original and lifted enumerations have identical ordering and
size, and every corresponding sum has the same original residue. -/
theorem sizeLift_correspondence (p : Nat) (L : Nat→Nat) (ws : List Nat)
    (h : ∀ w∈ws, L w%p=w%p) :
    List.Forall₂ (fun x y : Nat×Nat=>x.1%p=y.1%p ∧ x.2=y.2)
      (subsetSumSize (ws.map L)) (subsetSumSize ws) := by
  induction ws with
  | nil => exact .cons ⟨rfl,rfl⟩ .nil
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun v hv=>h v (by simp [hv]))
    simp only [List.map_cons,subsetSumSize]
    apply forall2_append ht
    exact forall2_liftmap p (L w) w hw _ _ ht
#print axioms sizeLift_correspondence
end Erdos287
namespace Erdos287
theorem forall2_filter_length {α β : Type*} {P : α→β→Prop}
    (f : α→Bool) (g : β→Bool) {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) (hf : ∀ x y,P x y→f x=g y) :
    (xs.filter f).length=(ys.filter g).length := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy h ih =>
    have he:=hf x y hxy
    simp only [List.filter_cons,he]
    split <;> simp_all
/-- The size class and original sum residue are recovered with the
correct multiplicity, not merely with existence of matching sums. -/
theorem sizeLift_count (p q t : Nat) (L : Nat→Nat) (ws : List Nat)
    (hc : p.Coprime q) (hp : 0<p) (hq : 0<q) (ht : t<p*q)
    (h1 : ∀ w∈ws,L w%p=w%p) (h2 : ∀ w∈ws,L w%q=1%q) :
    residueCount (p*q) t (allSubsetSums (ws.map L)) =
      ((subsetSumSize ws).filter (fun x=>x.1%p==t%p && x.2%q==t%q)).length := by
  rw [←subsetSumSize_sum,residueCount,List.filter_map,List.length_map]
  have hi : ∀ w∈ws.map L,w%q=1%q := by
    intro w h
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
    exact h2 v hv
  have hcorr := sizeLift_correspondence p L ws h1
  -- Restrict the pointwise equivalence to actual enumeration members.
  have hall : ∀ x∈subsetSumSize (ws.map L),
      (x.1%(p*q)==t%(p*q))=(x.1%p==t%p && x.2%q==t%q) := by
    intro x hx
    rw [Nat.mod_eq_of_lt ht]
    apply Bool.eq_iff_iff.mpr
    simpa using lifted_class_iff p q 0 t hc hp hq ht (ws.map L) hi x hx
  rw [List.filter_congr (by intro x hx; exact hall x hx)]
  apply forall2_filter_length _ _ hcorr
  intro x y hxy
  rw [hxy.1,hxy.2]
#print axioms sizeLift_count
end Erdos287
