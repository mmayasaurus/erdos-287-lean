module

public import FrontierArithmetic

@[expose] public section

namespace Erdos287

/-- Iterate modular exponentiation with a fixed small exponent. -/
def powerLadder (a q m bit : Nat) : Nat → Nat
  | 0 => a % m
  | j+1 => powModFuel (powerLadder a q m bit j) m bit q

theorem powerLadder_correct (a q m bit j : Nat) (hb : q < 2^bit) :
    powerLadder a q m bit j = a^(q^j) % m := by
  induction j with
  | zero => simp [powerLadder]
  | succ j ih =>
    rw [powerLadder, powModFuel_correct _ _ _ _ hb, ih, Nat.pow_succ q j, Nat.pow_mul]
    exact (Nat.pow_mod (a^(q^j)) q m).symm

/-- Checking an intermediate rung can replace an evaluation at the long
exponent 2 q^j. This is equality in the kernel, not a new primality assumption. -/
theorem powerLadder_squared_correct (a q m bit j : Nat) (hb : q < 2^bit) :
    (powerLadder a q m bit j)^2 % m = a^(2*q^j) % m := by
  rw [powerLadder_correct _ _ _ _ _ hb, Nat.mul_comm 2, Nat.pow_mul]
  exact (Nat.pow_mod (a^(q^j)) 2 m).symm

#print axioms powerLadder_correct
#print axioms powerLadder_squared_correct
end Erdos287
