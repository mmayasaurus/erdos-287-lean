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
