module
public import AnchorMassChain
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor168_no_counterexample (ys : List Nat) (h : Counterexample (24::ys))
    (hmax : ∀ d∈24::ys,d≤168) (hb : 168∈24::ys) : False := by
  obtain ⟨h120,h122,h124,h126,h127,h129⟩ :=
    anchor168_neighbors (24::ys) h hmax (by simp) hb
  have hm : ∀ d∈[24,120,122,124,126,127,129,168],d∈24::ys := by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | simp
  have hp : ∀ d∈24::ys,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have hh := anchor_chain_mass_lower 24 [120,122,124,126,127,129,168] ys (by decide) (by decide) hm hp h.2.2.1
  have hsum : unitSum (24::ys)=1 := (unitSum_one_iff _ hp).mpr h.2.2.2
  rw [hsum] at hh
  have hexact : (1:ℚ)<1/24+anchorChainExtra [24,120,122,124,126,127,129,168] := by decide +kernel
  exact (not_lt_of_ge hh) hexact
#print axioms anchor168_no_counterexample
end Erdos287
