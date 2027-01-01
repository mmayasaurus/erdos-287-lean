import XingBothContactInsertion
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- The only geometric obstruction to avoiding a prescribed finite set
of positions is an endpoint or two adjacent forbidden positions. -/
theorem xing_forbidden_geometry_iff (a b:ℕ) (F:Finset ℕ) (hab:a≤b)
    (hF:F⊆Finset.Icc a b):
    (∃ A⊆Finset.Icc a b,gapSafe A a b ∧ Disjoint A F) ↔
    a∉F ∧ b∉F ∧ (∀ n∈F,n+1∉F) := by
  constructor
  · rintro ⟨A,hA,hg,hd⟩
    have hh:=Finset.disjoint_left.mp hd
    refine ⟨hh hg.1,hh hg.2.1,?_⟩
    intro n hn hn'
    have hna:=Finset.mem_Icc.mp (hF hn)
    have hnb:=Finset.mem_Icc.mp (hF hn')
    rcases hg.2.2 n hna.1 (by omega) with h|h
    · exact hh h hn
    · exact hh h hn'
  · rintro ⟨ha,hb,hN⟩
    refine ⟨Finset.Icc a b\F,Finset.sdiff_subset,⟨?_,?_,?_⟩,?_⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,ha⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,hb⟩
    · intro i hi hib
      by_cases h:i∈F
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hN i h⟩)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hib.le⟩,h⟩)
    · exact Finset.disjoint_left.mpr (fun n hn hf => (Finset.mem_sdiff.mp hn).2 hf)

/-- A witness that avoids forbidden sites implies a canonical parity
baseline avoiding the same sites, with a cube of independent odd
insertions at all noncontact sites. This is geometry only. -/
theorem xing_forbidden_parity_cube (a b:ℕ) (F S A:Finset ℕ)
    (hab:a≤b) (ha:A⊆Finset.Icc a b) (hF:F⊆Finset.Icc a b)
    (hg:gapSafe A a b) (hd:Disjoint A F)
    (hS:∀ n∈S,Odd n∧a<n∧n<b∧n∉F∧n-1∉F∧n+1∉F):
    let E:=F.filter fun n=>n%2=0
    let P:=xingParityBaseline a b E
    Disjoint P S ∧ (∀ T⊆S,gapSafe (P∪T) a b ∧ Disjoint (P∪T) F) := by
  dsimp
  let E:=F.filter fun n=>n%2=0
  let O:=F.filter fun n=>n%2=1
  obtain ⟨hfa,hfb,hN⟩:=(xing_forbidden_geometry_iff a b F hab hF).mp ⟨A,ha,hg,hd⟩
  have hE:∀ n∈E,n%2=0:=fun n hn=>(Finset.mem_filter.mp hn).2
  have hO:∀ n∈O,n%2=1:=fun n hn=>(Finset.mem_filter.mp hn).2
  have hcon:∀ n∈O,n-1∉E∧n+1∉E∧n≠a∧n≠b:=by
    intro n hn
    have hnF: n∈F:=(Finset.mem_filter.mp hn).1
    have hmod:=hO n hn
    refine ⟨?_,?_,?_,?_⟩
    · intro hl
      have hh:=hN (n-1) (Finset.mem_filter.mp hl).1
      exact hh (by convert hnF using 1 <;> omega)
    · intro hr
      exact hN n hnF (Finset.mem_filter.mp hr).1
    · intro h; exact hfa (h ▸ hnF)
    · intro h; exact hfb (h ▸ hnF)
  have hS':∀ n∈S,Odd n∧a<n∧n<b∧n∉O∧n-1∉E∧n+1∉E:=by
    intro n hn
    obtain ⟨ho,hl,hr,h1,h2,h3⟩:=hS n hn
    exact ⟨ho,hl,hr,fun h=>h1 (Finset.mem_filter.mp h).1,fun h=>h2 (Finset.mem_filter.mp h).1,fun h=>h3 (Finset.mem_filter.mp h).1⟩
  obtain ⟨_,_,hs,h⟩:=xing_protected_odd_insertion a b E O S hab
    (fun h=>hfa (Finset.mem_filter.mp h).1) (fun h=>hfb (Finset.mem_filter.mp h).1) hE hO hcon hS'
  refine ⟨hs,?_⟩
  intro T hT
  obtain ⟨hg',hd'⟩:=h T hT
  refine ⟨hg',Finset.disjoint_left.mpr ?_⟩
  intro n hn hf
  by_cases hpar:n%2=0
  · rcases Finset.mem_union.mp hn with hnP|hnT
    · rcases Finset.mem_union.mp hnP with he|ho
      · exact (Finset.mem_filter.mp he).2.2 (Finset.mem_filter.mpr ⟨hf,hpar⟩)
      · have hh: n%2=1:=(Finset.mem_filter.mp ho).2.1
        omega
    · exact (hS n (hT hnT)).2.2.2.1 hf
  · exact Finset.disjoint_left.mp hd' hn (Finset.mem_filter.mpr ⟨hf,by omega⟩)

#print axioms xing_forbidden_geometry_iff
#print axioms xing_forbidden_parity_cube
end
end Erdos287
