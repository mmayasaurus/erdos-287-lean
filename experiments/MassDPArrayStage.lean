module
public import SizeMassDPConcrete
@[expose] public section
namespace Erdos287
/-- A certified row update using direct finite list indexing instead
of opaque array reductions in the kernel. -/
def listMassTable (T : List (List (Option (Nat×Nat)))) : MassTable :=
  fun r s => (T[r]?.getD [])[s]?.getD none

def listMass (p : Nat) (ws : List Nat) : List (List (Option (Nat×Nat))) :=
  match ws with
  | [] => (List.range p).map (fun r=>[zeroMass r 0])
  | w::vs =>
    let T:=listMassTable (listMass p vs)
    (List.range p).map (fun r=>(List.range (vs.length+2)).map (nextMass p w T r))
end Erdos287
namespace Erdos287
theorem listMassTable_map_toArray (T : List (List (Option (Nat×Nat)))) :
    arrayMassTable (T.map List.toArray).toArray=listMassTable T := by
  funext r s
  simp [arrayMassTable,listMassTable]
theorem denseMass_list (p : Nat) (ws : List Nat) :
    denseMass p ws=((listMass p ws).map List.toArray).toArray := by
  induction ws with
  | nil => apply Array.toList_inj.mp; simp [denseMass,listMass,Array.toList_range,Array.toList_map]
  | cons w vs ih =>
    rw [show denseMass p (w::vs)=(Array.range p).map (fun r => (Array.range (vs.length+2)).map (nextMass p w (arrayMassTable (denseMass p vs)) r)) from rfl]
    rw [ih,listMassTable_map_toArray]
    apply Array.toList_inj.mp; simp [listMass,Array.toList_range,Array.toList_map]; intro r hr; apply Array.toList_inj.mp; simp
#print axioms denseMass_list
end Erdos287
