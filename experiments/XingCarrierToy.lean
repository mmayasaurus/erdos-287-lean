import XingCarrierDeletion
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 2000000
def xingToyA : Finset ℕ := {1,3,5,7,9,11,13,15,21,33,35,39}
def xingToyS : Finset ℕ := {21,33,35,39,45,55,63,65,77,91,99,105,117,143,165,195,231,273,315,385,429,455,495,585,693,715,819,1001,1155,1287,1365}
def xingToyP : Finset ℕ := {9,5,7,11,13}
def xingToyEligible (n:ℕ) : Finset ℕ :=
  xingToyA.filter (fun a=>a∣n ∧ n/a≤90)
def xingToyC (a q:ℕ) : Finset ℕ :=
  xingToyS.filter (fun n=>a∈xingToyEligible n ∧ q∣n)
def xingToyW (a n:ℕ) : ℕ :=
  match a,n with
  | 3,21 => 1002001
  | 1,33 => 1002001
  | 1,35 => 1002001
  | 1,39 => 690752
  | 3,39 => 311249
  | 1,45 => 659776
  | 5,45 => 342225
  | 1,55 => 670761
  | 5,55 => 331240
  | 1,63 => 511225
  | 7,63 => 490776
  | 1,65 => 480249
  | 5,65 => 521752
  | 1,77 => 342225
  | 7,77 => 659776
  | 7,91 => 1002001
  | 3,99 => 1002001
  | 3,105 => 670761
  | 21,105 => 331240
  | 3,117 => 1002001
  | 13,143 => 1002001
  | 3,165 => 670761
  | 5,165 => 331240
  | 3,195 => 480249
  | 5,195 => 521752
  | 3,231 => 120737
  | 21,231 => 881264
  | 7,273 => 1002001
  | 5,315 => 511225
  | 7,315 => 490776
  | 5,385 => 342225
  | 7,385 => 328536
  | 11,385 => 331240
  | 11,429 => 1002001
  | 7,455 => 480249
  | 13,455 => 521752
  | 9,495 => 670761
  | 11,495 => 331240
  | 9,585 => 138024
  | 13,585 => 863977
  | 11,693 => 511225
  | 21,693 => 490776
  | 11,715 => 480249
  | 13,715 => 190512
  | 13,819 => 511225
  | 21,819 => 490776
  | 13,1001 => 342225
  | 33,1155 => 1002001
  | 33,1287 => 1002001
  | 21,1365 => 480249
  | 35,1365 => 521752
  | _,_ => 0
def xingToyB (a:ℕ) : ℕ :=
  match a with
  | 1 => 1171001
  | 3 => 1793499
  | 5 => 853450
  | 7 => 981552
  | 9 => 0
  | 11 => 842465
  | 13 => 1375202
  | 15 => 0
  | 21 => 811489
  | 33 => 1002001
  | 35 => 0
  | 39 => 0
  | _ => 0
theorem xing_toy_prefix : ∀ n∈xingToyS,∀ a∈xingToyEligible n,
    (∑ b∈(xingToyEligible n).filter (fun b=>b≤a),xingToyW b n)
      ≤min 1002001 (a^2*(45045/n)^2) := by decide +kernel
theorem xing_toy_rows : ∀ a∈xingToyA,∀ q∈xingToyP,
    xingToyB a≤∑ n∈xingToyC a q,xingToyW a n := by decide +kernel
theorem xing_toy_total : (∑ a∈xingToyA,xingToyB a)=8830659 := by decide +kernel
/-- With at most eight deleted sites, the abstract missing-row error
conditions still force strictly positive scaled energy. -/
theorem xing_toy_eight_deleted (D:Finset ℕ) (chosen err:ℕ→ℕ)
    (hq:∀ a∈xingToyA,chosen a∈xingToyP)
    (he:∀ a∈xingToyA,∀ n∈xingToyC a (chosen a),n∉D→a≤err n)
    (hk:D.card≤8) :
    814651≤∑ n∈xingToyS\D,(err n)^2*(45045/n)^2 := by
  have H:=carrier_deletion_budget xingToyA xingToyS D xingToyC chosen xingToyB err
    xingToyEligible xingToyW 45045 1002001 8
    (by intro a ha; exact Finset.filter_subset _ _)
    (by intro a ha; exact xing_toy_rows a ha (chosen a) (hq a ha))
    (by intro a ha n hn; exact (Finset.mem_filter.mp hn).2.1)
    xing_toy_prefix he hk
  rw [xing_toy_total] at H
  omega
#print axioms xing_toy_eight_deleted
end Erdos287
