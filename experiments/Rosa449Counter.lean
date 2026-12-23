module
public import ReusableModCount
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
