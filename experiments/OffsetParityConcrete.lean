module
public import OffsetParityOdd
@[expose] public section
namespace Erdos287
open Finset
/-- Rosa's one-hole example at modulus 449: unshifted holes are
identical, while the anchored correlation is determined by the pins. -/
theorem rosa_offset_449 :
    (({161}:Finset (ZMod 449)).filter (fun x=>x-0∈({161}:Finset (ZMod 449)))).card=1 ∧
    (({161}:Finset (ZMod 449)).filter (fun x=>x-50∈({161}:Finset (ZMod 449)))).card=0 := by decide +kernel
theorem rosa_offset_131 :
    (({70,95}:Finset (ZMod 131)).filter (fun x=>x-25∈({70,95}:Finset (ZMod 131)))).card=1 ∧
    (({70,95}:Finset (ZMod 131)).filter (fun x=>x-86∈({70,95}:Finset (ZMod 131)))).card=0 := by decide +kernel
#print axioms rosa_offset_449
#print axioms rosa_offset_131
end Erdos287
