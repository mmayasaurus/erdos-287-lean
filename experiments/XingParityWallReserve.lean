import XingSparseDyadicOmissions
open scoped BigOperators
namespace Erdos287

/-- Allow independent odd choices while certain even denominators
are forbidden. The two neighbors of each forbidden even are fixed
in the baseline; endpoint pins are explicit. -/
def xingParityBaseline (a b:ℕ) (F:Finset ℕ):Finset ℕ :=
    ((Finset.Icc a b).filter fun n=>n%2=0 ∧ n∉F) ∪
      ((Finset.Icc a b).filter fun n=>n%2=1∧(n-1∈F∨n+1∈F∨n=a∨n=b))

theorem xing_parity_wall_gap (a b:ℕ) (F T:Finset ℕ)
    (hab:a≤b) (ha:a∉F) (hb:b∉F) (hF:∀ n∈F,n%2=0):
    gapSafe (xingParityBaseline a b F∪T) a b := by
  have he:∀ n,a≤n→n≤b→n%2=0→n∉F→n∈xingParityBaseline a b F:=by
    intro n hn hm hp hf
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn,hm⟩,hp,hf⟩)
  have ho:∀ n,a≤n→n≤b→n%2=1→(n-1∈F∨n+1∈F∨n=a∨n=b)→n∈xingParityBaseline a b F:=by
    intro n hn hm hp hf
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn,hm⟩,hp,hf⟩)
  refine ⟨Finset.mem_union_left _ ?_,Finset.mem_union_left _ ?_,?_⟩
  · by_cases hp:a%2=0
    · exact he a le_rfl hab hp ha
    · exact ho a le_rfl hab (by omega) (by simp)
  · by_cases hp:b%2=0
    · exact he b hab le_rfl hp hb
    · exact ho b hab le_rfl (by omega) (by simp)
  · intro i hi hib
    by_cases hp:i%2=0
    · by_cases hf:i∈F
      · exact Or.inr (Finset.mem_union_left _ (ho (i+1) (by omega) (by omega) (by omega) (Or.inl (by simpa using hf))))
      · exact Or.inl (Finset.mem_union_left _ (he i hi hib.le hp hf))
    · by_cases hf:i+1∈F
      · exact Or.inl (Finset.mem_union_left _ (ho i hi hib.le (by omega) (Or.inr (Or.inl hf))))
      · exact Or.inr (Finset.mem_union_left _ (he (i+1) (by omega) (by omega) (by omega) hf))

/-- Excluding the charged neighbor set prevents double-counting. -/
theorem xing_parity_pool_disjoint (a b:ℕ) (F S:Finset ℕ)
    (hS:∀ n∈S,Odd n∧n∉({a,b}:Finset ℕ)∧n∉F.biUnion (fun j=>({j-1,j,j+1}:Finset ℕ))):
    Disjoint (xingParityBaseline a b F) S := by
  apply Finset.disjoint_left.mpr
  intro n hn hs
  obtain ⟨hodd,hends,hcontact⟩:=hS n hs
  have hpar:=Nat.odd_iff.mp hodd
  rcases Finset.mem_union.mp hn with he|ho
  · have :=(Finset.mem_filter.mp he).2.1
    omega
  · rcases (Finset.mem_filter.mp ho).2.2 with hl|hr|ha|hb
    · apply hcontact
      exact Finset.mem_biUnion.mpr ⟨n-1,hl,by have :=hpar;simp;omega⟩
    · apply hcontact
      exact Finset.mem_biUnion.mpr ⟨n+1,hr,by simp⟩
    · exact hends (by simp [ha])
    · exact hends (by simp [hb])

#print axioms xing_parity_wall_gap
#print axioms xing_parity_pool_disjoint
end Erdos287
