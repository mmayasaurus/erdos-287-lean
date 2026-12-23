module
public import SizeClassLift
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def lifts44937 : List Nat := [1592, 3405, 6217, 6254, 4071, 15134, 4515, 260, 4737, 11952, 12470, 3553, 5070, 1814, 6476, 5255, 14801, 13950, 5403, 10805, 1333, 16096, 2628, 3220, 5625, 2961, 11804, 12100, 5736, 2924, 1037, 5033, 1296, 5847, 5144, 9066]
def targets44937 : List Nat := [3330, 10065, 187, 6922, 13657, 3779, 10514, 636, 7371, 14106, 4228, 10963, 1085, 7820, 14555, 4677, 11412, 1534, 8269, 15004, 5126, 11861, 1983, 8718, 15453, 5575, 12310, 2432, 9167, 15902, 6024, 12759, 2881, 9616, 16351, 6473, 13208]
def sizeCounts449 : List Nat := [0, 0, 0, 14, 125, 863, 4347, 18586, 67324, 209819, 565782, 1338356, 2787500, 5146985, 8454692, 12400344, 16276263, 19148336, 20211011, 19148359, 16276140, 12400618, 8454457, 5147280, 2787551, 1338235, 566077, 209750, 67263, 18621, 4290, 855, 143, 17, 0, 0, 0]
def packed44937 := modCountPackedAux 16613 25 (digitMask 25 16613) lifts44937
theorem lift449_class : lifts44937.all (fun w=>w%37==1)=true := by decide +kernel
theorem targets449_class : (targets44937.map (·%37))=List.range 37 ∧ targets44937.all (fun t=>t%449==187)=true := by decide +kernel
theorem lifted449_count_total : packedDigitSum 16613 25 packed44937=2^lifts44937.length := by decide +kernel
theorem lifted449_counts : targets44937.map (fun t=> (packed44937 >>> (26*t)) &&& (2^26-1))=sizeCounts449 := by decide +kernel
#print axioms lifted449_count_total
#print axioms lifted449_counts
end Erdos287
namespace Erdos287
/-- All 37 entries recover actual subset counts, not mere residues.
The prior product-modulus equivalence identifies their size classes. -/
theorem lifted449_exact_counts :
    targets44937.map (fun t=>residueCount 16613 t (allSubsetSums lifts44937))=sizeCounts449 := by
  rw [←lifted449_counts]
  apply List.map_congr_left
  intro t ht
  have h := adaptive_packed_exact 16613 25 (by decide) lifts44937 lifted449_count_total t (by
    have he : targets44937.all (· <16613)=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp he) t ht))
  exact h.symm
#print axioms lifted449_exact_counts
end Erdos287
