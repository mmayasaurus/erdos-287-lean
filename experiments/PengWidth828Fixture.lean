import PengWidthCRT272
namespace Erdos287
def pengWidth828:Finset ℕ:={0,72,128,153,214,288,528,576,768,828}
theorem peng_width828_ten:
    pengWidth828.card=10 ∧ (∀ a∈pengWidth828,a≤828) ∧
      ∀ a∈pengWidth828,∀ b∈pengWidth828,a<b→b-a∣82141811219996821118818591052585472+a := by
  unfold pengWidth828
  decide +kernel
#print axioms peng_width828_ten
end Erdos287
