module
public import PackedListDigits
public import AdaptivePackedExact
public import Std
@[expose] public section
namespace Erdos287
/-- Encoding the two parity classes at separate residue positions in
modulus 2p. For odd p, parity and residue mod p identify the index. -/
def parityResidue (p r : Nat) (even : Bool) : Nat :=
    if r%2=(if even then 0 else 1) then r else r+p
theorem parityResidue_spec (p r : Nat) (hp : p%2=1) (hr : r<p) (even : Bool) :
    parityResidue p r even < 2*p ∧
    parityResidue p r even %p=r ∧
    parityResidue p r even %2=(if even then 0 else 1) := by
  let t : Nat := if even then 0 else 1
  change (if r%2=t then r else r+p)<2*p ∧
    (if r%2=t then r else r+p)%p=r ∧
    (if r%2=t then r else r+p)%2=t
  have ht : t<2 := by cases even <;> decide
  by_cases h : r%2=t
  · rw [if_pos h]; exact ⟨by omega,Nat.mod_eq_of_lt hr,h⟩
  · rw [if_neg h]
    refine ⟨by omega,?_,?_⟩
    · rw [Nat.add_mod_right,Nat.mod_eq_of_lt hr]
    · rw [Nat.add_mod,hp]; omega
/-- Shift every weight to an odd representative. Then subset cardinality
parity equals the parity of the sum, while the residue modulo p is
unchanged. -/
theorem oddWeight_sum_parity (xs : List Nat) (h : ∀ x∈xs,x%2=1) :
    xs.sum%2=xs.length%2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons]
    rw [Nat.add_mod,hx,ht,Nat.add_mod xs.length 1 2]
    omega
#print axioms parityResidue_spec
#print axioms oddWeight_sum_parity
end Erdos287
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- For parity counts on p=449, use modulus 898 and odd lifted weights;
one low-bit vector simultaneously recovers both classes. -/
def oddLift449 : List Nat := [245, 711, 829, 417, 479, 317, 25, 709, 247, 727, 347, 859, 131, 467, 639, 765, 433, 31, 15, 29, 435, 381, 383, 77, 237, 267, 579, 875, 797, 679, 139, 543, 847, 459, 205, 535]
def packed449Classes := modCountPackedAux 898 28 (digitMask 28 898) oddLift449
theorem packed449Classes_total :
  packedDigitSum 898 28 packed449Classes=2^oddLift449.length := by decide +kernel
theorem packed449Classes_results :
    ((packed449Classes >>> (29*636)) &&& (2^29-1))=76522965 ∧
    ((packed449Classes >>> (29*187)) &&& (2^29-1))=76527038 := by decide +kernel
theorem exact449_classes :
  residueCount 898 636 (allSubsetSums oddLift449)=76522965 ∧
  residueCount 898 187 (allSubsetSums oddLift449)=76527038 := by
  constructor
  · exact (adaptive_packed_exact 898 28 (by decide) oddLift449 packed449Classes_total 636 (by decide)).symm.trans packed449Classes_results.1
  · exact (adaptive_packed_exact 898 28 (by decide) oddLift449 packed449Classes_total 187 (by decide)).symm.trans packed449Classes_results.2
#print axioms exact449_classes
end Erdos287
