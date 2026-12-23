module
public import MassDPArrayStage
@[expose] public section
namespace Erdos287
def listMassStep (p w k : Nat) (T : List (List (Option (Nat×Nat)))) :=
  (List.range p).map (fun r=>(List.range (k+2)).map (nextMass p w (listMassTable T) r))
theorem listMass_cons (p w : Nat) (ws : List Nat) :
    listMass p (w::ws)=listMassStep p w ws.length (listMass p ws) := rfl
end Erdos287
