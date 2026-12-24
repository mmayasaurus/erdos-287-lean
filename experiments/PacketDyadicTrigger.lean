module
public import PacketDyadicFixture
public import TwoPatternMass
@[expose] public section
namespace Erdos287

/-- An omitted next site forces every member of a nonempty binary
packet when one member is adjacent to that site and both sides are
met. This transfers a forbidden high-valuation site to a full row
at a distinct prime or prime power, without scale assumptions. -/
theorem packet_trigger_right (xs packet : List Nat) (H c : Nat)
    (hH : 0<H) (hg : smallGaps xs)
    (hpat : quotientRow xs H∈[[],packet])
    (habs : H*c+1∉xs)
    (hl : ∃ d∈xs,d≤H*c) (hr : ∃ d∈xs,H*c+1≤d) :
    ∀ j∈packet,H*j∈xs := by
  have hc := (interior_pair_present xs (H*c) hg hl hr).resolve_right habs
  have hcm := (quotientRow_mem xs H c hH).mpr hc
  have h : quotientRow xs H=packet := by
    rcases List.mem_cons.mp hpat with e|e
    · rw [e] at hcm; simp at hcm
    · simpa using e
  intro j hj
  exact (quotientRow_mem xs H j hH).mp (h.symm ▸ hj)

/-- A triggered packet supplies its exact mass, rather than just
the lower bound of its adjacent member. -/
theorem packet_trigger_mass (xs packet : List Nat) (H c : Nat)
    (hH : 0<H) (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d)
    (hpat : quotientRow xs H∈[[],packet])
    (habs : H*c+1∉xs)
    (hl : ∃ d∈xs,d≤H*c) (hr : ∃ d∈xs,H*c+1≤d) :
    unitSum (xs.filter (fun d=>decide (H∣d)))=unitSum packet/(H:Rat) := by
  exact two_pattern_mass_of_selected xs packet H c hH hpos hpat
    ((interior_pair_present xs (H*c) hg hl hr).resolve_right habs)

#print axioms packet_trigger_right
#print axioms packet_trigger_mass
end Erdos287
