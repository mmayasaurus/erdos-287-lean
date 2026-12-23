module
public import Mathlib.Data.Finset.Powerset
public import ForcedOmissionEntropy
@[expose] public section
namespace Erdos287
open Finset
/-- Every subset of a stride-s lattice, s≥2, is independent in the
adjacency graph, regardless of how its bits are chosen. -/
theorem stride_independent (n s : ℕ) (I : Finset ℕ) (hs : 2≤s) :
    GapIndependent (I.image (fun i => n+s*i)) := by
  classical
  intro a ha b hb h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have e : s*i+1=s*j := by omega
  have hdiv : s ∣ 1 := by
    have h₁ : s ∣ s*i := dvd_mul_right _ _
    have h₂ : s ∣ s*i+1 := e ▸ dvd_mul_right s j
    exact (Nat.dvd_add_iff_right h₁).mpr h₂
  have hle := Nat.le_of_dvd (by decide : 0<1) hdiv
  omega

/-- Buffered cells can be combined without introducing adjacent holes. -/
theorem buffered_union_independent (A B : Finset ℕ)
    (hA : GapIndependent A) (hB : GapIndependent B)
    (hbuf : ∀ a∈A, ∀ b∈B, a+1≠b ∧ b+1≠a) :
    GapIndependent (A∪B) := by
  classical
  intro a ha b hb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact hA a ha b hb
  · exact (hbuf a ha b hb).1
  · exact (hbuf b hb a ha).2
  · exact hB a ha b hb

#print axioms stride_independent
#print axioms buffered_union_independent
end Erdos287
