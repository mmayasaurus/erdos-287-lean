module
public import ReusableModCount
@[expose] public section
namespace Erdos287
/-- Direct independent exact checks of the ordinary second-moment
correction to Rosa's two signed-moment witnesses. -/
def rosaMomentDelta (a b c d : Nat) : Nat :=
    (2^13*2*(a^2+b^2+331^2-d^2-c^2))%331
theorem rosa_moment_delta : rosaMomentDelta 38 116 77 105=34 ∧
    rosaMomentDelta 38 144 77 104=96 := by decide +kernel
#print axioms rosa_moment_delta
end Erdos287
namespace Erdos287
/-- A nontrivial symmetric kernel can preserve the second moment modulo
331; the second moment alone does not pin the full count vector. -/
theorem moment_invisible : (2^2+4^2 : Nat)%331=(1^2+130^2)%331 ∧
    ([2,4]:List Nat) ≠ [1,130] := by decide +kernel
-- A locally feasible candidate from the new bounded-kernel search.
theorem moment_invisible_at_target : (76^2+159^2:Nat)%331=(18^2+44^2)%331 := by decide +kernel
#print axioms moment_invisible
#print axioms moment_invisible_at_target
end Erdos287
