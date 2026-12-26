import BoundedDigitRefine
import ReserveCorrection
open scoped BigOperators
namespace Erdos287

def seed120Sites : Finset ℕ := {10,12,20,30,60,120}
def digit840Sites : Finset ℕ := {140,168,210,280,420,840}
def refined840Sites : Finset ℕ := seed120Sites∪digit840Sites

/-- The six available digit choices sum to 21, but one choice
always supplies the requested residue and costs at most 6. -/
theorem digit840_cheap_cover : ∀ r<7,∃ S⊆digit840Sites,(∑ i∈S,840/i)%7=r ∧ ∑ i∈S,840/i≤6 := by
  intro r hr
  have h : ∃ S∈digit840Sites.powerset,(∑ i∈S,840/i)%7=r ∧ ∑ i∈S,840/i≤6 := by
    interval_cases r <;> decide +kernel
  obtain ⟨S,hS,hs⟩:=h
  exact ⟨S,Finset.mem_powerset.mp hS,hs⟩

theorem seed120_full : attainsInterval seed120Sites (fun i=>840/i/7) 0 35 := by
  intro n hn hn'
  have h:∃ S∈seed120Sites.powerset,∑ i∈S,840/i/7=n := by
    interval_cases n <;> decide +kernel
  obtain ⟨S,hS,hs⟩:=h
  exact ⟨S,Finset.mem_powerset.mp hS,hs⟩

theorem cheap840_interval : attainsInterval refined840Sites (fun i=>840/i) 6 245 := by
  have hscale:∀ i∈seed120Sites,7∣840/i := by
    intro i hi
    simp [seed120Sites] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h:=bounded_digit_refine seed120Sites digit840Sites (fun i=>840/i) 0 35 7 6
    (by decide) (by decide +kernel) hscale seed120_full digit840_cheap_cover
  exact h

theorem cheap840_gap_safe (n:ℕ) (hn:6≤n) (hn':n≤245) :
    ∃ V⊆Finset.Icc 9 841,gapSafe V 9 841 ∧
      (∑ i∈V,(1:ℚ)/i)=(∑ i∈(Finset.Icc 9 841:Finset ℕ),(1:ℚ)/i)-(n:ℚ)/840 := by
  apply exact_reserve_correction (Finset.Icc 9 841) refined840Sites 9 841 840 0 6 245 n _
    (by decide) _ _ cheap840_interval hn hn' (by ring)
  · refine ⟨by simp,by simp,?_⟩
    intro i hi hj
    exact Or.inl (Finset.mem_Icc.mpr ⟨hi,by omega⟩)
  · intro i hi
    simp [refined840Sites,seed120Sites,digit840Sites] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms digit840_cheap_cover
#print axioms seed120_full
#print axioms cheap840_interval
#print axioms cheap840_gap_safe
end Erdos287
