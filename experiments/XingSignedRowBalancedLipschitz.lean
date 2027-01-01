import XingBalancedProductLipschitz
import Mathlib.NumberTheory.Chebyshev
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Actual changed-cofactor product bounds imply exact cancellation of the whole signed
row even for growing cofactor ranges. -/
theorem xing_signed_row_balanced_lipschitz (S:Finset ℕ) (pos:ℕ→Bool) (M K p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hS:∀ n∈S,0<n∧n≤M) (hK:¬p^e∣K)
    (L r:ℕ) (hL:1≤L) (hH:M/p^e≤H) (hLH:L≤H)
    (hcount:(S.filter (fun n=>p^e∣n∧pos n=true)).card=(S.filter (fun n=>p^e∣n∧pos n=false)).card)
    (hcard:(S.filter (fun n=>p^e∣n∧pos n=true)).card≤r)
    (hband:∀ n∈S,p^e∣n→L≤n/p^e)
    (hsize:r*((H-L)*((S.filter fun n=>p^e∣n).card-1)*H^((S.filter fun n=>p^e∣n).card-1-1))<p)
    (hgrid:(xingSignedGridMass S pos).den∣K):
    xingSignedGridMass (S.filter fun n=>p^e∣n) pos=0 := by
  apply xing_signed_row_balanced_product S pos M K p e H hp he hS hK L r hL hH hLH hcount hcard hband _ hgrid
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (xing_nat_pow_spread L H _ hLH)) hsize
#print axioms xing_signed_row_balanced_lipschitz
end
end Erdos287
