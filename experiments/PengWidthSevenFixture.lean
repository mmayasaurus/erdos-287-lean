import PengWidthSharpFixtures
namespace Erdos287
/-- Seven distinct compatible labels attain the theoretical
minimum width 32, with a positive common translation. -/
theorem peng_width_seven_sharp:
    ({0,5,8,14,16,20,32}:Finset ℕ).card=7 ∧
    ∀ a∈({0,5,8,14,16,20,32}:Finset ℕ),
      ∀ b∈({0,5,8,14,16,20,32}:Finset ℕ),a<b→b-a∣132160+a := by decide +kernel
theorem peng_width_seven_optimal (A:Finset ℕ) (u H:ℕ) (hu:0<u) (hH:0<H)
    (hmax:∀ a∈A,a≤H) (hcard:7≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):32≤H := by
  have h:=peng_width_clique_exponential A u H hu hmax hdiv hH
  exact (Nat.pow_le_pow_right (by decide : 0<2) (show 5≤A.card-2 by omega)).trans h
#print axioms peng_width_seven_sharp
#print axioms peng_width_seven_optimal
end Erdos287
