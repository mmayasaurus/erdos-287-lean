import QuadraticCertificate42
import ConditionalParity
open scoped BigOperators
namespace QuadraticSumCertificate
open NonlinearParity42 QuadraticCertificate42

/-- An explicit degree-two cancellation certificate: f₀=z(1+a+b),
f₁=z+1, f₂=a+b. Then f₀+f₁+z f₂=1.
This is the polynomial analogue of the preceding XOR certificate. -/
def f (j : Fin 3) (x : Fin 42→Bool) : ZMod 2 :=
    if j=0 then bit x 41*(1+bit x 5+bit x 9)
    else if j=1 then bit x 41+1
    else bit x 5+bit x 9
def g (j : Fin 3) (x : Fin 42→Bool) : ZMod 2 :=
    if j=2 then bit x 41 else 1
theorem identity (x : Fin 42→Bool) : (∑ j,f j x*g j x)=1 := by
  rw [Fin.sum_univ_three]
  simp [f,g]
  ring_nf
  have h2 : (2:ZMod 2)=0 := by decide +kernel
  simp [h2]
theorem local_vanish (x : Fin 42→Bool) (h : N x=D) : ∀ j,f j x=0 := by
  intro j
  fin_cases j
  · exact rhs121 x h
  · have hh := (rhs169 x h).1
    simp [f,hh]
    decide +kernel
  · have hh := (rhs169 x h).2
    simp [f,hh]
    exact (show ∀ a : ZMod 2,a+a=0 by decide +kernel) _
theorem polynomial_no_target (x : Fin 42→Bool) : N x≠D := by
  intro h
  exact ConditionalParity.polynomial_certificate f g identity ⟨x,local_vanish x h⟩
#print axioms identity
#print axioms polynomial_no_target
end QuadraticSumCertificate
