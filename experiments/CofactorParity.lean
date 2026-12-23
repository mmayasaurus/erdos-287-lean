module
public import CofactorPairReduction
@[expose] public section
namespace Erdos287

/-- Except for the prime 2, every adjacent cofactor equation must have
    one even and one odd cofactor. This is an exact local sieve condition. -/
theorem adjacent_cofactor_opposite_parity (a b p q : Nat)
    (hp : p%2=1) (hq : q%2=1) (h : a*p+1=b*q) :
    (a%2=0 ∧ b%2=1) ∨ (a%2=1 ∧ b%2=0) := by
  have he := congrArg (fun x=>x%2) h
  simp only [Nat.add_mod,Nat.mul_mod,hp,hq,Nat.mul_one,Nat.mod_mod] at he
  omega

#print axioms adjacent_cofactor_opposite_parity
end Erdos287
