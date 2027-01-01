import PengWidthCliqueTight
namespace Erdos287
/-- Small sharp cases for the width bound, including a
six-label complete template of width 16 whose translation
is 560 rather than the product of all gap moduli. -/
theorem peng_width_three_sharp:
    ({0,1,2}:Finset ℕ).card=3 ∧
    ∀ a∈({0,1,2}:Finset ℕ),∀ b∈({0,1,2}:Finset ℕ),a<b→b-a∣2+a := by decide +kernel
theorem peng_width_four_sharp:
    ({0,1,2,4}:Finset ℕ).card=4 ∧
    ∀ a∈({0,1,2,4}:Finset ℕ),∀ b∈({0,1,2,4}:Finset ℕ),a<b→b-a∣8+a := by decide +kernel
theorem peng_width_five_sharp:
    ({0,2,4,5,8}:Finset ℕ).card=5 ∧
    ∀ a∈({0,2,4,5,8}:Finset ℕ),∀ b∈({0,2,4,5,8}:Finset ℕ),a<b→b-a∣40+a := by decide +kernel
theorem peng_width_six_sharp:
    ({0,4,7,8,10,16}:Finset ℕ).card=6 ∧
    ∀ a∈({0,4,7,8,10,16}:Finset ℕ),∀ b∈({0,4,7,8,10,16}:Finset ℕ),a<b→b-a∣560+a := by decide +kernel
theorem peng_width_six_optimal (A:Finset ℕ) (u H:ℕ) (hu:0<u) (hH:0<H)
    (hmax:∀ a∈A,a≤H) (hcard:6≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):16≤H := by
  have h:=peng_width_clique_exponential A u H hu hmax hdiv hH
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show 4≤A.card-2 by omega)).trans h
#print axioms peng_width_three_sharp
#print axioms peng_width_four_sharp
#print axioms peng_width_five_sharp
#print axioms peng_width_six_sharp
#print axioms peng_width_six_optimal
end Erdos287
