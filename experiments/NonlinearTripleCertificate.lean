import NonlinearTriple59
import ConditionalParity
open scoped BigOperators
namespace NonlinearTripleCertificate
open NonlinearTriple59

def bit (x : Fin 59→Bool) (i : Fin 59) : ZMod 2 := if x i then 1 else 0
def f (j : Fin 4) (x : Fin 59→Bool) : ZMod 2 :=
  if j=0 then bit x 8 * bit x 52
  else if j=1 then (1+bit x 46)*(1+bit x 52)
  else if j=2 then bit x 52*(1+bit x 8)
  else bit x 46+bit x 52
def g (j : Fin 4) (x : Fin 59→Bool) : ZMod 2 :=
  if j=3 then 1+bit x 52 else 1

theorem generic_identity : ∀ a b c : ZMod 2,
    a*c + (1+b)*(1+c) + c*(1+a) + (b+c)*(1+c)=1 := by decide +kernel

theorem identity (x : Fin 59→Bool) : (∑ j,f j x*g j x)=1 := by
  rw [Fin.sum_univ_four]
  simp only [f,g]
  -- expand finite index cases, then use the small abstract identity.
  norm_num
  exact generic_identity _ _ _

theorem local_vanish (x : Fin 59→Bool) (h : N x=D) : ∀ j,f j x=0 := by
  have h1:=target25 x h
  have h2:=target121 x h
  have h3:=target23 x h
  have a : ∀ u v : Bool,¬(u=true∧v=true)→(if u then (1:ZMod 2) else 0)*(if v then 1 else 0)=0 := by decide +kernel
  have b : ∀ u v : Bool,u=true∨v=true→(1+(if u then (1:ZMod 2) else 0))*(1+(if v then 1 else 0))=0 := by decide +kernel
  have c : ∀ u v : Bool,(v=true→u=true)→(if v then (1:ZMod 2) else 0)*(1+(if u then 1 else 0))=0 := by decide +kernel
  have d : ∀ u v : Bool,u=v→(if u then (1:ZMod 2) else 0)+(if v then 1 else 0)=0 := by decide +kernel
  intro j
  fin_cases j
  · exact a _ _ h1
  · exact b _ _ h2.1
  · exact c _ _ h2.2
  · exact d _ _ h3

theorem polynomial_no_target (x : Fin 59→Bool) : N x≠D := by
  intro h
  exact ConditionalParity.polynomial_certificate f g identity ⟨x,local_vanish x h⟩
#print axioms polynomial_no_target
end NonlinearTripleCertificate
