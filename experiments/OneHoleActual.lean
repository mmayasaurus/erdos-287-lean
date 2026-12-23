module
public import RequestBitset
public import SupportSaturation
@[expose] public section
namespace Erdos287
-- The free reciprocal weights of cofactors 11..22 excluding 12 and 22,
-- cleared by their interval LCM.  The actual hole is joint contact target.
def oneHoleFree : List Nat := ((List.range' 11 12).filter (fun c=>c != 12 && c != 22)).map (fun c=>232792560/c)
def oneHoleTarget : Nat := (127-((232792560/12+232792560/22)%127))%127
theorem one_hole_exact : bitReach 127 oneHoleFree = 2^127-1-2^oneHoleTarget := by decide +kernel
theorem one_hole_target_missing : (bitReach 127 oneHoleFree).testBit oneHoleTarget=false := by decide +kernel
theorem one_hole_single12 : (requestBits 127 232792560 [12] (List.range' 11 12)).testBit 0=true := by decide +kernel
theorem one_hole_single22 : (requestBits 127 232792560 [22] (List.range' 11 12)).testBit 0=true := by decide +kernel
theorem one_hole_joint_missing : (requestBits 127 232792560 [12,22] (List.range' 11 12)).testBit 0=false := by decide +kernel
#print axioms one_hole_exact
#print axioms one_hole_joint_missing
end Erdos287
