import PengWidthCRT256
namespace Erdos287
def pengWidth272:Finset ℕ:={0,48,108,144,153,208,216,258,272}
theorem peng_width272_nine:
    pengWidth272.card=9 ∧ (∀ a∈pengWidth272,a≤272) ∧
      ∀ a∈pengWidth272,∀ b∈pengWidth272,a<b→b-a∣42594198961392+a := by
  unfold pengWidth272
  decide +kernel
#print axioms peng_width272_nine
end Erdos287
