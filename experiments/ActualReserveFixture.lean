import ReserveCorrection
open scoped BigOperators
namespace Erdos287

def seed60 : Finset ℕ := {10,12,20,30,60}
def digits420 : Finset ℕ := {14,28,42,84}
def reserve420 : Finset ℕ := insert 140 (seed60∪digits420)

theorem seed60_interval : attainsInterval seed60 (fun i=>60/i) 0 17 := by
  intro n hn hn'
  have he : ∃ S∈seed60.powerset,∑ i∈S,60/i=n := by
    interval_cases n <;> decide +kernel
  obtain ⟨S,hS,hs⟩:=he
  exact ⟨S,Finset.mem_powerset.mp hS,hs⟩

theorem digit420_residues : ∀ r<7,∃ S⊆digits420,(∑ i∈S,420/i)%7=r := by
  intro r hr
  have he : ∃ S∈digits420.powerset,(∑ i∈S,420/i)%7=r := by
    interval_cases r <;> decide +kernel
  obtain ⟨S,hS,hs⟩:=he
  exact ⟨S,Finset.mem_powerset.mp hS,hs⟩

theorem reserve420_interval : attainsInterval reserve420 (fun i=>420/i) 60 122 := by
  have hscale : ∀ i∈seed60,7∣420/i := by
    intro i hi
    simp [seed60] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
  have hold : attainsInterval seed60 (fun i=>420/i/7) 0 17 := by
    intro n hn hn'
    obtain ⟨S,hS,hs⟩:=seed60_interval n hn hn'
    refine ⟨S,hS,?_⟩
    rw [←hs]
    apply Finset.sum_congr rfl
    intro i hi
    have he:=hS hi
    simp [seed60] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> decide
  have h := reserve_digit_refine seed60 digits420 (fun i=>420/i) 0 17 7
    (by decide) (by decide +kernel) hscale hold digit420_residues
  have hh : attainsInterval (seed60∪digits420) (fun i=>420/i) 60 119 := by
    convert h using 1 <;> decide +kernel
  exact reserve_width_extend (seed60∪digits420) (fun i=>420/i) 60 119 140
    (by decide +kernel) (by decide) (by decide) hh

/-- Genuine reciprocal repair with a sevenfold finer grid: every
target in this 63-point interval is exactly attainable by safe
deletions from the full list. Not an integer-sum counterexample. -/
theorem reserve420_exact_fixture (n:ℕ) (hn:60≤n) (hn':n≤122) :
    ∃ V⊆Finset.Icc 9 141,gapSafe V 9 141 ∧
      (∑ i∈V,(1:ℚ)/i)=(∑ i∈(Finset.Icc 9 141:Finset ℕ),(1:ℚ)/i)-(n:ℚ)/420 := by
  apply exact_reserve_correction (Finset.Icc 9 141) reserve420 9 141 420 0 60 122 n _
    (by decide) _ _ reserve420_interval hn hn' (by ring)
  · refine ⟨by simp,by simp,?_⟩
    intro i hi hj
    exact Or.inl (Finset.mem_Icc.mpr ⟨hi,by omega⟩)
  · intro i hi
    simp [reserve420,seed60,digits420] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms seed60_interval
#print axioms digit420_residues
#print axioms reserve420_interval
#print axioms reserve420_exact_fixture
end Erdos287
