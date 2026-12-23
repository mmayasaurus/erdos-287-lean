module
public import ConditionalRowCompact
@[expose] public section
namespace Erdos287
def compactTable (T : List (Option Nat)) : CompactMass := fun r=>T[r]?.getD none
def compactListStep (p w : Nat) (f : Bool) (T : List (Option Nat)) : List (Option Nat) :=
  (List.range p).map (compactStep p w f (compactTable T))
def compactList (p : Nat) : List (Nat×Bool) → List (Option Nat)
  | [] => (List.range p).map (fun r=>if r=0 then some 0 else none)
  | (w,f)::ws => compactListStep p w f (compactList p ws)
theorem compact_table_step (p w : Nat) (f : Bool) (T : List (Option Nat)) :
    compactTable (compactListStep p w f T)=compactStep p w f (compactTable T) := by
  funext r
  by_cases hr : r<p
  · simp [compactTable,compactListStep,List.getElem?_map,List.getElem?_range,hr]
  · simp [compactTable,compactListStep,List.getElem?_map,List.getElem?_range,hr,compactStep]
theorem compact_list_eq (p : Nat) (hp : 0<p) (ws : List (Nat×Bool)) :
    compactTable (compactList p ws)=compactMass p ws := by
  induction ws with
  | nil =>
    funext r
    by_cases hr : r<p
    · simp [compactTable,compactList,compactMass,List.getElem?_map,List.getElem?_range,hr]
    · have hn : r≠0 := by omega
      simp [compactTable,compactList,compactMass,List.getElem?_map,List.getElem?_range,hr,hn]
  | cons wf ws ih =>
    obtain ⟨w,f⟩:=wf
    simp [compactList,compactMass,compact_table_step,ih]
#print axioms compact_list_eq
end Erdos287
