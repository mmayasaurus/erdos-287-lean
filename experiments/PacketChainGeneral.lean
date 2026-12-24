module
public import PacketDyadicTrigger
@[expose] public section
namespace Erdos287
/-- Left-hand adjacency is the second orientation of the packet trigger. -/
theorem packet_trigger_left (xs packet : List Nat) (H c n : Nat)
    (hH : 0<H) (hg : smallGaps xs)
    (hpat : quotientRow xs H∈[[],packet]) (he : n+1=H*c)
    (habs : n∉xs) (hl : ∃ d∈xs,d≤n) (hr : ∃ d∈xs,n+1≤d) :
    ∀ j∈packet,H*j∈xs := by
  have hc := (interior_pair_present xs n hg hl hr).resolve_left habs
  rw [he] at hc
  have hcm := (quotientRow_mem xs H c hH).mpr hc
  have h : quotientRow xs H=packet := by
    rcases List.mem_cons.mp hpat with e|e
    · rw [e] at hcm; simp at hcm
    · simpa using e
  intro j hj
  exact (quotientRow_mem xs H j hH).mp (h.symm ▸ hj)

/-- A known absent member of the nonzero alternative switches the
entire packet off. This can spread further omissions and triggers. -/
theorem packet_switch_off (xs packet : List Nat) (H c : Nat)
    (hH : 0<H) (hpat : quotientRow xs H∈[[],packet])
    (hc : c∈packet) (habs : H*c∉xs) :
    ∀ j, H*j∉xs := by
  intro j hj
  have hmem := (quotientRow_mem xs H j hH).mpr hj
  rcases List.mem_cons.mp hpat with e|e
  · rw [e] at hmem; simp at hmem
  · have hh : quotientRow xs H=packet := by simpa using e
    exact habs ((quotientRow_mem xs H c hH).mp (hh.symm ▸ hc))
#print axioms packet_trigger_left
#print axioms packet_switch_off
end Erdos287
