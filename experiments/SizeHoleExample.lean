module
public import SizeClassLift
@[expose] public section
namespace Erdos287
/-- Exact size 4 is forbidden for zero sums of reciprocals of 1..8
modulo 31 even though sizes 3,5,6 are attainable. The lifted modulus
encodes size with q=9. -/
def row31lifts : List Nat := [1, 109, 145, 163, 118, 181, 226, 190]
def row31targets : List Nat := [0, 217, 155, 93, 31, 248, 186, 124, 62]
def row31packed := modCountPackedAux 279 4 (digitMask 4 279) row31lifts
theorem row31_total : packedDigitSum 279 4 row31packed=2^row31lifts.length := by decide +kernel
theorem row31_sizes :
    (row31targets.map (fun t=> decide (0<((row31packed >>> (5*t)) &&& 31)))) =
    [true,false,false,true,false,true,true,false,false] := by decide +kernel
#print axioms row31_sizes
end Erdos287
