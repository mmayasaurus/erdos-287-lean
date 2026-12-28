import PairDigitDifference
open scoped Pointwise BigOperators
namespace Erdos287
/-- Every prime-field residue can be realized using disjoint
binary switches, once there are at least p-1 nonzero weights.
No cardinality change is required. -/
theorem finite_prime_pair_coverage {ι:Type*} [DecidableEq ι]
    (p:ℕ) (hp:p.Prime) (E:Finset ι) (w:ι→ZMod p)
    (hw:∀ q∈E,w q≠0) (hcard:p≤E.card+1):
    ∀ t:ZMod p,∃ F⊆E,∑ q∈F,w q=t := by
  classical
  let R:=fun E:Finset ι=>E.powerset.image (fun F=>∑ q∈F,w q)
  have hR:∀ E:Finset ι,(∀ q∈E,w q≠0)→min p (E.card+1)≤(R E).card:=by
    intro E
    induction E using Finset.induction_on with
    | empty=>simp [R]
    | @insert a E ha ih=>
      intro h
      have hE:∀ q∈E,w q≠0:=fun q hq=>h q (Finset.mem_insert_of_mem hq)
      have haw:w a≠0:=h a (Finset.mem_insert_self _ _)
      have hpair:({0,w a}:Finset (ZMod p)).card=2:=by simp [haw,Ne.symm haw]
      have hne:(R E).Nonempty:=⟨0,Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp⟩⟩
      have hCD:=ZMod.cauchy_davenport hp (s:=({0,w a}:Finset (ZMod p))) (t:=R E) (by simp) hne
      rw [hpair] at hCD
      have hsub:({0,w a}:Finset (ZMod p))+R E⊆R (insert a E):=by
        intro u hu
        obtain ⟨x,hx,y,hy,rfl⟩:=Finset.mem_add.mp hu
        obtain ⟨F,hF,rfl⟩:=Finset.mem_image.mp hy
        have hFE:=Finset.mem_powerset.mp hF
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact Finset.mem_image.mpr ⟨F,Finset.mem_powerset.mpr (hFE.trans (Finset.subset_insert _ _)),by simp⟩
        · have han:a∉F:=fun h=>ha (hFE h)
          exact Finset.mem_image.mpr ⟨insert a F,Finset.mem_powerset.mpr (Finset.insert_subset_insert _ hFE),by simp [Finset.sum_insert han]⟩
      have hh:=Finset.card_le_card hsub
      have hi:=ih hE
      rw [Finset.card_insert_of_notMem ha]
      omega
  haveI : NeZero p:=⟨hp.ne_zero⟩
  have hd:=hR E hw
  rw [min_eq_left hcard] at hd
  have hc:(R E).card=Fintype.card (ZMod p):=by
    rw [ZMod.card]
    exact le_antisymm (by simpa using Finset.card_le_univ (s:=R E)) hd
  have he:=Finset.eq_univ_of_card _ hc
  intro t
  have ht:t∈R E:=by simp [he]
  obtain ⟨F,hF,hh⟩:=Finset.mem_image.mp ht
  exact ⟨F,Finset.mem_powerset.mp hF,hh⟩
#print axioms finite_prime_pair_coverage
end Erdos287
