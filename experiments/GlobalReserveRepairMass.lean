module
public import ReserveRepairGap
public import DisjointRowRepair
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- All disjoint rows with enough saturated even reserves can be
repaired while retaining an odd backbone and all prescribed bits.
This is a simultaneous modular construction, not an exact sum-one
construction. The row weights and moduli may differ. -/
theorem global_reserve_repair_mass (A U : ℕ) (T P I : Finset ℕ)
    (mass : ℕ→ℕ) (R : ℕ→Finset ℕ) (J : ℕ→Finset ℕ)
    (V : ℕ→ℕ→Finset ℕ) (w : ℕ→ℕ→ℕ)
    (hp : ∀ p∈I,0<p)
    (hdis : ∀ p∈I,∀ q∈I,p≠q → Disjoint (R p) (R q))
    (hcover : ∀ p∈I,∀ i∈J p,V p i⊆R p)
    (hinner : ∀ p∈I,∀ i∈J p,∀ j∈J p,i≠j → Disjoint (V p i) (V p j))
    (hsize : ∀ p∈I,(P∩R p).card<(J p).card)
    (hsat : ∀ p∈I,∀ i∈J p,∀ r<p,∃ S⊆V p i,(∑ x∈S,w p x)%p=r)
    (heven : ∀ p∈I,∀ i∈J p,∀ x∈V p i,x%2=0)
    (hodd : ∀ x,A≤x → x≤U → x%2=1 → x∈T) :
    ∃ T' : Finset ℕ,
      (∀ x∈P,x∈T'↔x∈T) ∧
      (∀ p∈I,p∣∑ x∈T'∩R p,w p x) ∧
      (∀ n,A≤n → n<U → n∈T'∨n+1∈T') ∧
      (∀ x, x∉I.biUnion R → (x∈T'↔x∈T)) ∧
      (∑ x∈T',mass x) ≤ (∑ x∈T,mass x)+(∑ x∈I.biUnion R,mass x) ∧
      (∑ x∈T,mass x) ≤ (∑ x∈T',mass x)+(∑ x∈I.biUnion R,mass x) := by
  classical
  let Good (p : ℕ) (S : Finset ℕ) :=
    (∀ x∈P∩R p,x∈S↔x∈T) ∧
    (∀ x∈T∩R p,x%2=1 → x∈S) ∧ p∣∑ x∈S,w p x
  have havail : ∀ p∈I,∃ S : Finset ℕ,S⊆R p ∧ Good p S := by
    intro p hpI
    obtain ⟨j,hj,havoid⟩ := untouched_reserve (J p) (P∩R p) (V p) (hinner p hpI) (hsize p hpI)
    let k := ∑ x∈((T∩R p)\V p j),w p x
    let r := (p-k%p)%p
    obtain ⟨Z,hZ,hmod⟩ := hsat p hpI j hj r (Nat.mod_lt _ (hp p hpI))
    let S := ((T∩R p)\V p j)∪Z
    refine ⟨S,?_,?_,?_,?_⟩
    · exact union_subset (fun x hx=>(mem_inter.mp (mem_sdiff.mp hx).1).2) (hZ.trans (hcover p hpI j hj))
    · intro x hx
      have hn : x∉V p j := fun h=>Finset.disjoint_left.mp havoid h hx
      have hnZ : x∉Z := fun h=>hn (hZ h)
      have hxR := (mem_inter.mp hx).2
      simp [S,hn,hnZ,hxR]
    · intro x hx hxo
      have hn : x∉V p j := fun h=>by have e:=heven p hpI j hj x h;omega
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hn⟩)
    · have hz : Disjoint ((T∩R p)\V p j) Z := by
        exact Finset.disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hx).2 (hZ hy))
      rw [show S=((T∩R p)\V p j)∪Z from rfl,sum_union hz]
      apply Nat.dvd_iff_mod_eq_zero.mpr
      change (k+∑ x∈Z,w p x)%p=0
      rw [Nat.add_mod,hmod]
      dsimp [r]
      have hk := Nat.mod_lt k (hp p hpI)
      by_cases he : k%p=0
      · simp [he]
      · have hlt : p-k%p<p := by omega
        rw [Nat.mod_eq_of_lt hlt]
        rw [show k%p+(p-k%p)=p by omega,Nat.mod_self]
  obtain ⟨S,hS,hGood⟩ := disjoint_row_repair I R Good hdis havail
  let T' := (T\I.biUnion R)∪S
  have hrow (p : ℕ) (hi : p∈I) : T'∩R p=S∩R p := by
    ext x
    simp only [T',mem_inter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨⟨ht,hn⟩|hs,hr⟩
      · exact False.elim (hn (mem_biUnion.mpr ⟨p,hi,hr⟩))
      · exact ⟨hs,hr⟩
    · rintro ⟨hs,hr⟩
      exact ⟨Or.inr hs,hr⟩
  refine ⟨T',?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    by_cases h : x∈I.biUnion R
    · obtain ⟨p,hi,hr⟩ := mem_biUnion.mp h
      have pp := (hGood p hi).1 x (mem_inter.mpr ⟨hx,hr⟩)
      have e := hrow p hi
      have em := congrArg (fun F : Finset ℕ => x∈F) e
      simp [hr] at em
      exact em.trans (by simpa [hr] using pp)
    · have hn : x∉S := fun e=>h (hS e)
      simp [T',h,hn]
  · intro p hi
    rw [hrow p hi]
    exact (hGood p hi).2.2
  · have ho : ∀ x,A≤x → x≤U → x%2=1 → x∈T' := by
      intro x hA hU hxo
      have ht := hodd x hA hU hxo
      by_cases h : x∈I.biUnion R
      · obtain ⟨p,hi,hr⟩ := mem_biUnion.mp h
        have hm := (hGood p hi).2.1 x (mem_inter.mpr ⟨ht,hr⟩) hxo
        exact mem_union_right _ (mem_inter.mp hm).1
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,h⟩)
    intro n hn hu
    by_cases he : n%2=1
    · exact Or.inl (ho n hn (by omega) he)
    · exact Or.inr (ho (n+1) (by omega) (by omega) (by omega))
  · intro x hx
    have hn : x∉S := fun h=>hx (hS h)
    simp [T',hx,hn]
  · have hd : Disjoint (T\I.biUnion R) S := disjoint_left.mpr
      (fun x hx hy => (mem_sdiff.mp hx).2 (hS hy))
    have h1 := sum_le_sum_of_subset_of_nonneg (f:=mass) (sdiff_subset (s:=T) (t:=I.biUnion R)) (fun i _ _=>Nat.zero_le _)
    have h2 := sum_le_sum_of_subset_of_nonneg (f:=mass) hS (fun i _ _=>Nat.zero_le _)
    rw [show T'=(T\I.biUnion R)∪S from rfl,sum_union hd]
    omega
  · have h1 : T⊆T'∪I.biUnion R := by
      intro x hx
      by_cases h : x∈I.biUnion R
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have h2 := sum_le_sum_of_subset_of_nonneg (f:=mass) h1 (fun i _ _=>Nat.zero_le _)
    have h3 : Disjoint T' ((I.biUnion R) \ T') := disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp hy).2 hx)
    have he : T'∪I.biUnion R = T'∪((I.biUnion R) \ T') := by ext x; simp
    rw [he,sum_union h3] at h2
    have h4 := sum_le_sum_of_subset_of_nonneg (f:=mass) (sdiff_subset (s:=I.biUnion R) (t:=T')) (fun i _ _=>Nat.zero_le _)
    omega
#print axioms global_reserve_repair_mass
end Erdos287
