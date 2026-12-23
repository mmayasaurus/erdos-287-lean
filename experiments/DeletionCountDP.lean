module
public import Std
@[expose] public section
namespace Erdos287
/-- Exact multiplicity rather than mere reachability.  Each retained
weight adds the translated vector of counts. -/
def multiplicities (p : Nat) : List Nat→Nat→Nat
  | [],r => if r%p=0 then 1 else 0
  | w::ws,r => multiplicities p ws r +
      multiplicities p ws ((p+r%p-w%p)%p)

theorem multiplicity_delete_recurrence (p w r : Nat) (ws : List Nat) :
    multiplicities p (w::ws) r =
      multiplicities p ws r + multiplicities p ws ((p+r%p-w%p)%p) := rfl

-- The three anchored cofactor requests at 1409 use exact weights
-- cleared by lcm(1,...,18).  Test with a vector to avoid recomputation.
def countPacked (p bits : Nat) : List Nat→Nat
  | []=>1
  | w::ws=>
    let a:=countPacked p bits ws
    let b:=(w%p)*bits
    let k:=p*bits
    a+(((a<<<b) &&& (2^k-1)) ||| (a >>> (k-b)))
def deletion1409Row (req : List Nat) : Nat :=
  let cs:=List.range' 1 18
  let D:=12252240
  let f:=cs.filter (fun c => !(req.contains c))
  let t:=(1409-(req.map (fun c=>D/c)).sum%1409)%1409
  ((countPacked 1409 19 (f.map (fun c=>D/c))) >>> (19*t)) &&& (2^19-1)
theorem deletion_1409_joint_count : deletion1409Row [13,17]=44 := by decide +kernel
theorem deletion_1409_total_count : deletion1409Row []=180 := by decide +kernel
theorem deletion_1409_single_a : deletion1409Row [13]=93 := by decide +kernel
theorem deletion_1409_single_b : deletion1409Row [17]=88 := by decide +kernel
#print axioms deletion_1409_joint_count
end Erdos287
