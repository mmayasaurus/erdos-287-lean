module
public import ReservePreservesPins
public import ReserveGapParity
@[expose] public section
namespace Erdos287
open Finset
/-- Exact modular repair with arbitrary finitely many pinned sites
and a complete odd backbone. The hypothesis that reserves contain only
even sites keeps the gap bound intact throughout. -/
theorem reserve_repair_gap_and_pins (A U p : ℕ) (I P T : Finset ℕ)
    (R : ℕ→Finset ℕ) (w : ℕ→ℕ)
    (hp : 0<p)
    (hd : ∀ i∈I,∀ j∈I,i≠j → Disjoint (R i) (R j))
    (hcard : P.card<I.card)
    (hsat : ∀ i∈I,∀ r<p,∃ S⊆R i,(∑ x∈S,w x)%p=r)
    (heven : ∀ i∈I,∀ x∈R i,x%2=0)
    (hodd : ∀ x,A≤x → x≤U → x%2=1 → x∈T) :
    ∃ T' : Finset ℕ,
      (∀ x∈P,x∈T'↔x∈T) ∧ p∣(∑ x∈T',w x) ∧
      (∀ n,A≤n → n<U → n∈T' ∨ n+1∈T') := by
  classical
  obtain ⟨j,hj,hdis⟩ := untouched_reserve I P R hd hcard
  let k := ∑ x∈(T\R j),w x
  let r := (p-k%p)%p
  obtain ⟨S,hS,hmod⟩ := hsat j hj r (Nat.mod_lt _ hp)
  let T' := (T\R j)∪S
  refine ⟨T',?_,?_,?_⟩
  · intro x hx
    have hn : x∉R j := fun h=>Finset.disjoint_left.mp hdis h hx
    have hn' : x∉S := fun h=>hn (hS h)
    simp [T',hn,hn']
  · have hd' : Disjoint (T\R j) S := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp hx).2 (hS hy)
    rw [show T'=(T\R j)∪S from rfl,sum_union hd']
    apply Nat.dvd_iff_mod_eq_zero.mpr
    change (k+∑ x∈S,w x)%p=0
    rw [Nat.add_mod,hmod]
    dsimp [r]
    have hk := Nat.mod_lt k hp
    by_cases he : k%p=0
    · simp [he]
    · have hlt : p-k%p<p := by omega
      rw [Nat.mod_eq_of_lt hlt]
      rw [show k%p+(p-k%p)=p by omega,Nat.mod_self]
  · have ho : ∀ x,A≤x → x≤U → x%2=1 → x∈T' := by
      intro x ha hu hh
      have hn : x∉R j := fun hx=>by have h:=heven j hj x hx;omega
      exact mem_union_left _ (mem_sdiff.mpr ⟨hodd x ha hu hh,hn⟩)
    intro n hn hu
    by_cases h : n%2=1
    · exact Or.inl (ho n hn (by omega) h)
    · exact Or.inr (ho (n+1) (by omega) (by omega) (by omega))
#print axioms reserve_repair_gap_and_pins
end Erdos287
