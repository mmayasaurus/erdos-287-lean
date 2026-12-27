import HarmonicDyadicTransfer
open scoped BigOperators
namespace Erdos287

/-- No upper dyadic denominator can be changed by a family of exact
harmonic cycle blocks, each sharing an odd high prime. The proof
uses the actual cyclic parity property and the paired divisibility
bound, rather than a hypothesis on the parity of individual blocks. -/
theorem harmonic_cycle_upper_dyadic_invariant
    {I : Type*} [Fintype I] [DecidableEq I]
    (p x y z inp outp : I→ℕ) (next : Equiv.Perm I)
    (M e d : ℕ) (hepos : 0<e)
    (hp : ∀ i,Odd (p i))
    (hhigh : ∀ i,M<2*(p i*2^e))
    (hpos : ∀ i,0<x i∧0<y i∧0<z i)
    (hb : ∀ i,x i≤M∧y i≤M∧z i≤M)
    (hdist : ∀ i,x i≠y i∧x i≠z i∧y i≠z i)
    (he : ∀ i,x i*(y i+z i)=y i*z i)
    (hdiv : ∀ i,p i∣x i ∧ p i∣y i ∧ p i∣z i)
    (hi : ∀ i,inp i=x i∨inp i=y i∨inp i=z i)
    (ho : ∀ i,outp i=x i∨outp i=y i∨outp i=z i)
    (hd : ∀ i,inp i≠outp i)
    (hcontact : ∀ i,outp i+1=inp (next i)∨inp (next i)+1=outp i)
    (hdy : 2^e∣d) :
    ∀ i,d≠x i∧d≠y i∧d≠z i := by
  have hpar := (actual_harmonic_cycle_parity x y z inp outp next he hi ho hd hcontact).2.2
  intro i
  have hf : ¬(d=x i∨d=y i∨d=z i) := by
    intro h
    have hh := harmonic_cyclic_block_dyadic_bound (p i) (x i) (y i) (z i) M e d
      (hp i) (hpos i) (hb i) (hdist i) (he i) (hdiv i) (hpar i) h hdy hepos
    exact (not_le_of_gt (hhigh i)) hh
  tauto

#print axioms harmonic_cycle_upper_dyadic_invariant
end Erdos287
