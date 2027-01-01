import PengStrictWidthCRTAll
namespace Erdos287
/-- An explicit eight-label compatible template of width 120.
The earlier proof shows width 64 impossible; the computational
search suggesting 120 is minimal needs a separate certificate. -/
def pengWidth120:Finset ℕ:={0,21,30,48,60,80,112,120}
theorem peng_width120_eight:
    pengWidth120.card=8 ∧ (∀ a∈pengWidth120,a≤120) ∧
      ∀ a∈pengWidth120,∀ b∈pengWidth120,a<b→b-a∣16642767120+a := by
  unfold pengWidth120
  decide +kernel
#print axioms peng_width120_eight
end Erdos287
