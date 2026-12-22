module

public import CompactPrime

@[expose] public section

namespace Erdos287

def squareSteps (m : Nat) : Nat → Nat → Nat
  | 0, a => a % m
  | t+1, a => let r := squareSteps m t a; r*r % m

theorem squareSteps_correct (a m t : Nat) : squareSteps m t a = a^(2^t) % m := by
  induction t with
  | zero => simp [squareSteps]
  | succ t ih =>
    simp only [squareSteps, ih, Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    exact (Nat.mul_mod _ _ _).symm

theorem shared_lucas (q j p a f g : Nat) (hp : 2 < p) (hq : 0 < q)
    (e : p-1 = q * 2^(j+1))
    (bound : p-1 < 2^f) (qbound : q < 2^g)
    (half : powModFuel (squareSteps p j a) p g q = p-1)
    (other : (let r := squareSteps p j a; r*r % p) ≠ 1) :
    lucasChecks q p a f := by
  have e2 : (p-1)/2 = q * 2^j := by
    rw [e, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have eq : (p-1)/q = 2^(j+1) := by
    rw [e, Nat.mul_comm, Nat.mul_div_cancel _ hq]
  have hlf : (p-1)/2 < 2^f :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
  have hqf : (p-1)/q < 2^f :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bound
  apply lucasChecks_of_half q p a f hp ⟨q * 2^j, by rw [e, Nat.pow_succ]; ac_rfl⟩ bound
  · rw [powModFuel_correct _ _ _ _ hlf, e2, Nat.mul_comm q, Nat.pow_mul]
    rw [powModFuel_correct _ _ _ _ qbound, squareSteps_correct] at half
    exact (Nat.pow_mod _ _ _).trans half
  · rw [powModFuel_correct _ _ _ _ hqf, eq, ← squareSteps_correct]
    exact other

#print axioms shared_lucas
end Erdos287
