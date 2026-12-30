import CompactSparseEndpointAvoid
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- If endpoint exponents increase strictly within a bounded block, any
given signed cofactor contact can spoil at most one endpoint. -/
theorem contact_slot_card (p q k l K E F m:ℕ) (hp:p.Prime) (hq:q.Prime) (hpq:p≠q)
    (hk:0<k) (hl:0<l) (hbig:q^K+1<k*p^E) (c:ℤ) (hc:c=1∨c= -1)
    (a b:ℕ→ℕ) (ha:∀ i<m,a i≤K) (hb:∀ i<m,b i≤K)
    (hinj:Set.InjOn a (↑(Finset.range m):Set ℕ)) :
    ((Finset.range m).filter (fun i=>(k:ℤ)*p^(E+a i)-(l:ℤ)*q^(F+b i)=c)).card≤1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  obtain ⟨hi',h1⟩:=Finset.mem_filter.mp hi
  obtain ⟨hj',h2⟩:=Finset.mem_filter.mp hj
  apply hinj hi' hj'
  exact power_contact_block_unique p q k l K E F hp hq hpq hk hl hbig c hc
    (a i) (b i) (a j) (b j) (ha i (Finset.mem_range.mp hi')) (hb i (Finset.mem_range.mp hi'))
    (ha j (Finset.mem_range.mp hj')) (hb j (Finset.mem_range.mp hj')) h1 h2

/-- A finite collection of such forbidden contacts cannot spoil a block
with more distinct endpoint choices than contacts. -/
theorem contact_slots_avoid (m:ℕ) (J:Finset ℕ) (bad:ℕ→Finset ℕ)
    (hcard:∀ j∈J,(bad j).card≤1) (hm:J.card<m) :
    ∃ i<m,∀ j∈J,i∉bad j := by
  classical
  have hc:(J.biUnion bad).card≤J.card:=by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ j∈J,1:=Finset.sum_le_sum hcard
      _ = J.card:=by simp
  by_contra! h
  have hsub:Finset.range m⊆J.biUnion bad:=by
    intro i hi
    obtain ⟨j,hj,hij⟩:=h i (Finset.mem_range.mp hi)
    exact Finset.mem_biUnion.mpr ⟨j,hj,hij⟩
  have :=Finset.card_le_card hsub
  rw [Finset.card_range] at this
  omega

#print axioms contact_slot_card
#print axioms contact_slots_avoid
end Erdos287.FreeLayerLift
