import HighCycleData
import Mathlib.Tactic
namespace HighCycleResidual
open HighCycleData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def inds19 : List ℕ := [3,8,18,23,29,34,41,51,57]
def inds23 : List ℕ := [2,8,14,21,27,37,42,49,57]
def inds31 : List ℕ := [2,11,19,28,41,50,63]
def bits (m : ℕ) (i : ℕ) : Bool := m.testBit i
def maskSum (m : ℕ) (ws : List ℕ) : ℕ :=
    (ws.zipIdx.map fun (w,i) => if bits m i then w else 0).sum
def projMask (m : ℕ) (positions : List ℕ) : ℕ :=
    (positions.zipIdx.map fun (j,i) => if bits m j then 2^i else 0).sum
def menu (p t : ℕ) (ws : List ℕ) (pos : List ℕ) : List ℕ :=
    (((List.range (2^ws.length)).filter fun m => maskSum m ws % p == t)
      |>.map fun m => projMask m pos).eraseDups
def m19 := menu 19 2 [11,6,5,4,4,14,13,9,18] [1,6,8]
def m23 := menu 23 22 [14,21,6,15,16,22,20,3,4] [0,1,8]
def m31 := menu 31 18 [4,3,21,29,17,22,18] [0,4]
def live := (List.range 16).filter fun m =>
    (m19.contains (projMask m [1,2,3])) && (m23.contains (projMask m [0,1,3])) && (m31.contains (projMask m [0,2]))
theorem weights_exact :
    weights = starts.map (fun d => D/d-D/(d+1)) ∧
    base = (fixed.map (fun d => D/d)).sum+(starts.map (fun d => D/(d+1))).sum ∧
    (∀ d ∈ fixed, d∣D) ∧ (∀ d∈starts,d∣D ∧ d+1∣D) ∧ base<D ∧ D<base+weights.sum := by decide +kernel
theorem row_data_exact :
    (List.range starts.length).filter (fun i => weights[i]!%19 != 0)=inds19 ∧
    (List.range starts.length).filter (fun i => weights[i]!%23 != 0)=inds23 ∧
    (List.range starts.length).filter (fun i => weights[i]!%31 != 0)=inds31 ∧
    inds19.map (fun i => weights[i]!%19)=[11,6,5,4,4,14,13,9,18] ∧
    inds23.map (fun i => weights[i]!%23)=[14,21,6,15,16,22,20,3,4] ∧
    inds31.map (fun i => weights[i]!%31)=[4,3,21,29,17,22,18] ∧
    target%19=2 ∧ target%23=22 ∧ target%31=18 ∧
    Nat.Prime 19 ∧ Nat.Prime 23 ∧ Nat.Prime 31 ∧ 351<19*19 := by decide +kernel
#eval m19
#eval m23
#eval m31
#eval live
theorem residual_survives : live=[2,4,5,8,10,12,13,14,15] := by decide +kernel
theorem pairwise_projections_survive :
    ((m19.map (fun m=>projMask m [0,2])).eraseDups).length = 4 := by decide +kernel
#print axioms weights_exact
#print axioms row_data_exact
#print axioms residual_survives
end HighCycleResidual
