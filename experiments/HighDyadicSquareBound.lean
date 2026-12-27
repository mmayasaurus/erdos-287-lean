import DyadicCycleInvariant
namespace Erdos287

/-- For a prime row above the square root of M the dyadic bound
becomes a scale-based obstruction: 4q²<M. -/
theorem high_dyadic_square_bound (p q M : ℕ)
    (hp : M<p*p) (h : 2*(p*q)≤M) (hq : 0<q) :
    4*q*q<M := by
  have hp' : 0<p := by
    by_contra! hn
    have h0 : p=0 := by omega
    rw [h0,mul_zero] at hp
    omega
  have h1 : 2*q<p := by
    by_contra! hh
    have hpq := Nat.mul_le_mul_left p hh
    nlinarith
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (by omega : 0<2*q)
  nlinarith only [h2,h]

/-- A full cycle of such high-prime triples cannot alter a single
site whose dyadic square exceeds the stated bound. -/
theorem high_dyadic_cycle_square_invariant
    {I : Type*} [Fintype I] [DecidableEq I]
    (p x y z inp outp : I→ℕ) (next : Equiv.Perm I)
    (M e d : ℕ) (hepos : 0<e)
    (hp : ∀ i,Odd (p i))
    (hhigh : ∀ i,M<p i*p i)
    (hpos : ∀ i,0<x i∧0<y i∧0<z i)
    (hb : ∀ i,x i≤M∧y i≤M∧z i≤M)
    (hdist : ∀ i,x i≠y i∧x i≠z i∧y i≠z i)
    (he : ∀ i,x i*(y i+z i)=y i*z i)
    (hdiv : ∀ i,p i∣x i ∧ p i∣y i ∧ p i∣z i)
    (hi : ∀ i,inp i=x i∨inp i=y i∨inp i=z i)
    (ho : ∀ i,outp i=x i∨outp i=y i∨outp i=z i)
    (hd : ∀ i,inp i≠outp i)
    (hcontact : ∀ i,outp i+1=inp (next i)∨inp (next i)+1=outp i)
    (hdy : 2^e∣d) (hscale : M≤4*2^e*2^e) :
    ∀ i,d≠x i∧d≠y i∧d≠z i := by
  apply harmonic_cycle_upper_dyadic_invariant p x y z inp outp next M e d hepos hp _ hpos hb hdist he hdiv hi ho hd hcontact hdy
  intro i
  by_contra! hn
  have hh := high_dyadic_square_bound (p i) (2^e) M (hhigh i) hn (by positivity)
  omega

#print axioms high_dyadic_square_bound
#print axioms high_dyadic_cycle_square_invariant
end Erdos287
