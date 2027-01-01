import XingBothContactResidualJoin
import XingParityWallReserve
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Whenever an even forbidden position has no adjacent forbidden odd,
the parity baseline includes both of its neighbors. Protected odd
reserve sites avoid these forced positions and may be independently
added. -/
theorem xing_protected_odd_insertion (a b:ℕ) (E O S:Finset ℕ)
    (hab:a≤b) (ha:a∉E) (hb:b∉E)
    (hE:∀ n∈E,n%2=0) (hO:∀ n∈O,n%2=1)
    (hcontact:∀ n∈O,n-1∉E∧n+1∉E∧n≠a∧n≠b)
    (hS:∀ n∈S,Odd n∧a<n∧n<b∧n∉O∧n-1∉E∧n+1∉E):
    let A:=xingParityBaseline a b E
    gapSafe A a b ∧ Disjoint A O ∧ Disjoint A S ∧
      ∀ T⊆S,gapSafe (A∪T) a b ∧ Disjoint (A∪T) O := by
  dsimp
  let A:=xingParityBaseline a b E
  have hgap:gapSafe A a b:=by simpa using xing_parity_wall_gap a b E ∅ hab ha hb hE
  have hdis:Disjoint A O:=by
    apply Finset.disjoint_left.mpr
    intro n hn ho
    obtain ⟨hl,hr,ha',hb'⟩:=hcontact n ho
    rcases Finset.mem_union.mp hn with h|h
    · have hpar: n%2=0:=(Finset.mem_filter.mp h).2.1
      have hodd:=hO n ho
      omega
    · exact ((Finset.mem_filter.mp h).2.2).elim hl (fun H=>H.elim hr (fun H=>H.elim ha' hb'))
  have hsdis:Disjoint A S:=by
    apply Finset.disjoint_left.mpr
    intro n hn hs
    obtain ⟨hodd,hna,hnb,_,hl,hr⟩:=hS n hs
    rcases Finset.mem_union.mp hn with h|h
    · have hpar:n%2=0:=(Finset.mem_filter.mp h).2.1
      have hh:=Nat.odd_iff.mp hodd
      omega
    · exact ((Finset.mem_filter.mp h).2.2).elim hl (fun H=>H.elim hr (fun H=>by omega))
  refine ⟨hgap,hdis,hsdis,?_⟩
  intro T hT
  refine ⟨xing_parity_wall_gap a b E T hab ha hb hE,?_⟩
  apply Finset.disjoint_left.mpr
  intro n hn ho
  rcases Finset.mem_union.mp hn with h|h
  · exact Finset.disjoint_left.mp hdis h ho
  · exact (hS n (hT h)).2.2.2.1 ho

#print axioms xing_protected_odd_insertion
end
end Erdos287
