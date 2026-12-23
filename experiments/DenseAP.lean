module
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Basic
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- Every nine-site word with no adjacent holes contains a retained
three-term arithmetic progression of step at most three. -/
theorem dense_nine_AP :
    ∀ S : Finset (Fin 9),
    (∀ i : Fin 8, (⟨i.val, by omega⟩ : Fin 9) ∈ S ∨ (⟨i.val+1, by omega⟩ : Fin 9) ∈ S) →
    ∃ a b c : Fin 9, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a.val < b.val ∧ b.val-a.val=c.val-b.val ∧ b.val<c.val ∧ b.val-a.val≤3 := by
  decide +kernel

#print axioms dense_nine_AP
end Erdos287

namespace Erdos287
/-- Translated version of the nine-site lemma, allowing arbitrary scale. -/
theorem dense_nine_AP_translate (S : Finset ℕ) (m : ℕ)
    (h : ∀ i : Fin 8, (m+i.val)∈S ∨ (m+i.val+1)∈S) :
    ∃ a b c : ℕ, a∈S ∧ b∈S ∧ c∈S ∧ m≤a ∧ c≤m+8 ∧
      a<b ∧ b<c ∧ b-a=c-b ∧ b-a≤3 := by
  let T : Finset (Fin 9) := Finset.univ.filter (fun i => m+i.val∈S)
  have hT : ∀ i : Fin 8, (⟨i.val, by omega⟩ : Fin 9) ∈ T ∨
      (⟨i.val+1, by omega⟩ : Fin 9) ∈ T := by
    intro i
    simpa [T,Nat.add_assoc] using h i
  obtain ⟨a,b,c,ha,hb,hc,hab,he,hbc,hd⟩ := dense_nine_AP T hT
  refine ⟨m+a.val,m+b.val,m+c.val,?_,?_,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · simpa [T] using ha
  · simpa [T] using hb
  · simpa [T] using hc

#print axioms dense_nine_AP_translate
end Erdos287
