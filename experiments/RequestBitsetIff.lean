module
public import RequestBitsetExact
@[expose] public section
namespace Erdos287
/-- Exact correspondence, with no assumption beyond unique candidate labels.
This packages both directions for downstream experiments. -/
theorem requestBits_iff (p A : Nat) (hp : 0 < p) (req cs : List Nat)
    (hnd : cs.Nodup) (r : Nat) (hr : r < p) :
    (requestBits p A req cs).testBit r = true ↔
      ∃ ks : List Nat, ks.Sublist cs ∧
      (∀ a ∈ req, a ∈ cs → a ∈ ks) ∧ (ks.map (fun c => A/c)).sum % p = r := by
  constructor
  · exact requestBits_sound p A hp req cs r hr
  · intro h
    obtain ⟨ks,hsub,hreq,hsum⟩ := h
    rw [← hsum]
    exact requestBits_complete p A hp req cs ks hnd hsub hreq
#print axioms requestBits_iff

end Erdos287
