module
public import ReusableModCount
public import AdaptivePackedExact
@[expose] public section
namespace Erdos287
def weights449 : List Nat := [245, 262, 380, 417, 30, 317, 25, 260, 247, 278, 347, 410, 131, 18, 190, 316, 433, 31, 15, 29, 435, 381, 383, 77, 237, 267, 130, 426, 348, 230, 139, 94, 398, 10, 205, 86]
theorem rosa449_odd_check :
    ((modCountPackedAux 449 1 (digitMask 1 449) weights449 >>> (2*187)) &&& 3)=1 := by decide +kernel
theorem rosa449_true_positive : 0<residueCount 449 187 (allSubsetSums weights449) := by
  have h := modCountFast_exact 449 1 (by decide) weights449 187 (by decide)
  rw [rosa449_odd_check] at h
  omega
#print axioms rosa449_true_positive
end Erdos287
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def exact449Bits : Nat := modCountPackedAux 449 28 (digitMask 28 449) weights449
theorem exact449_total : packedDigitSum 449 28 exact449Bits=2^weights449.length := by decide +kernel
theorem exact449_value : ((exact449Bits >>> (29*187)) &&& (2^29-1))=153050003 := by decide +kernel
theorem exact449_count : residueCount 449 187 (allSubsetSums weights449)=153050003 :=
    (adaptive_packed_exact 449 28 (by decide) weights449 exact449_total 187 (by decide)).symm.trans exact449_value
#print axioms exact449_count
end Erdos287
