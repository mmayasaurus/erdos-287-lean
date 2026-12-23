module
public import PackedRecursiveSound
@[expose] public section
namespace Erdos287
/-- Keeping only a residue class of each count after every step is
exact for the final count modulo q. This requires no assumption that
the actual counts fit in q. -/
def modMultiplicities (p q : Nat) : List Nat→Nat→Nat
  | [],r => (if r%p=0 then 1 else 0)%q
  | w::ws,r => (modMultiplicities p q ws r +
      modMultiplicities p q ws ((p+r%p-w%p)%p))%q
theorem modMultiplicities_correct (p q : Nat) (ws : List Nat) (r : Nat) :
    modMultiplicities p q ws r=multiplicities p ws r%q := by
  induction ws generalizing r with
  | nil => rfl
  | cons w ws ih =>
    simp only [modMultiplicities,multiplicities,ih]
    rw [Nat.mod_add_mod,Nat.add_mod_mod]
/-- Nonzero modular count certifies feasibility; zero is not generally
a certificate of impossibility. -/
theorem modMultiplicities_positive (p q : Nat) (ws : List Nat) (r : Nat)
    (h : modMultiplicities p q ws r≠0) : 0<multiplicities p ws r := by
  rw [modMultiplicities_correct] at h
  apply Nat.pos_of_ne_zero
  intro he
  simp [he] at h
#print axioms modMultiplicities_correct
#print axioms modMultiplicities_positive
end Erdos287
