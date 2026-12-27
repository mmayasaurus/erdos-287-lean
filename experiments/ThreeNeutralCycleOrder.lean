import HighTripleCycleTransfer
namespace Erdos287

/-- For the three-block mixed cycle, the second singleton-deletion
block is necessarily larger than BOTH singletons in the opposite-
orientation contact. It cannot be interposed between adjacent sites. -/
theorem three_neutral_cycle_singleton_order (x y z t:ℕ)
    (hx:x<t) (hxy:adjacentSites x y) (hzt:adjacentSites z t)
    (hzx:z≠x) (hzy:z≠y):x<z∧y<z:=by
  unfold adjacentSites at *
  rcases hxy with h|h <;> rcases hzt with h'|h' <;> omega

/-- Transfer the ordered contact restriction to actual edges.
Block A and C delete their respective singleton; block B restores its
singleton. The three-cycle can occur only with C above A and B. -/
theorem actual_three_neutral_cycle_order {I:Type*}
    (A B:Finset ℕ) (label:ℕ→I) (i j k:I) (x y z:ℕ)
    (hx:∀ t∈A\B,label t=i→t=x)
    (hy:∀ t∈B\A,label t=j→t=y)
    (hz:∀ t∈A\B,label t=k→t=z)
    (hpartner:∀ t∈B\A,label t=i→x<t)
    (hzx:z≠x) (hzy:z≠y)
    (h1:blockEdge A B label i j)
    (h3:blockEdge A B label k i):x<z∧y<z:=by
  obtain ⟨t,ht,r,hr,had,htl,hrl⟩:=h1
  obtain ⟨u,hu,v,hv,hadv,hul,hvl⟩:=h3
  rw [hx t ht htl,hy r hr hrl] at had
  rw [hz u hu hul] at hadv
  exact three_neutral_cycle_singleton_order x y z v (hpartner v hv hvl) had hadv hzx hzy

#print axioms three_neutral_cycle_singleton_order
#print axioms actual_three_neutral_cycle_order
end Erdos287
