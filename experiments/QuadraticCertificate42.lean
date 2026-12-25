import NonlinearParity42
import ConditionalParity
open scoped BigOperators
namespace QuadraticCertificate42
open NonlinearParity42

def bit (x : Fin 42→Bool) (i : Fin 42) : ZMod 2 := if x i then 1 else 0

theorem rhs121 (x : Fin 42→Bool) (h : N x=D) :
    bit x 41*(1+bit x 5+bit x 9)=0 := by
  apply ConditionalParity.conditional_to_quadratic
  intro he
  have hb : x 41=true := by
    by_cases hx : x 41=true
    · exact hx
    · simp [bit,hx] at he
  have hn := target121 x h hb
  have aux : ∀ a b : Bool,a≠b→(if a then (1:ZMod 2) else 0)+(if b then 1 else 0)=1 := by decide +kernel
  exact aux _ _ hn

theorem rhs169 (x : Fin 42→Bool) (h : N x=D) :
    bit x 41=1 ∧ bit x 5=bit x 9 := by
  obtain ⟨h1,h2⟩ := target169 x h
  simp [bit,h1,h2]

theorem quadratic_no_target (x : Fin 42→Bool) : N x≠D := by
  intro h
  obtain ⟨h1,h2⟩ := rhs169 x h
  exact ConditionalParity.quadratic_exclusion _ _ _ (rhs121 x h) h1 h2

/-- Actual global assignment satisfying all local affine consequences:
fill unaddressed sites arbitrarily, using the two compatible witnesses. -/
noncomputable def globalWitness (i : Fin 42) : Bool :=
  if h : ∃ j : Fin 7,idx121 j=i then x121 (Classical.choose h)
  else if h : ∃ j : Fin 5,idx169 j=i then x169 (Classical.choose h)
  else false

theorem idx121_inj : ∀ a b : Fin 7,idx121 a=idx121 b→a=b := by decide +kernel
theorem idx169_inj : ∀ a b : Fin 5,idx169 a=idx169 b→a=b := by decide +kernel

theorem global121 (i : Fin 7) : globalWitness (idx121 i)=x121 i := by
  unfold globalWitness
  have h : ∃ j : Fin 7,idx121 j=idx121 i := ⟨i,rfl⟩
  rw [dif_pos h]
  congr 1
  exact idx121_inj _ _ (Classical.choose_spec h)
theorem global169 (i : Fin 5) : globalWitness (idx169 i)=x169 i := by
  unfold globalWitness
  split_ifs with h h'
  · exact affine_glue _ _ (Classical.choose_spec h)
  · congr 1
    exact idx169_inj _ _ (Classical.choose_spec h')
  · exact (h' ⟨i,rfl⟩).elim

theorem all_affine_consistent :
    ∃ x : Fin 42→Bool,
      (∀ c : Fin 7→ZMod 2,∀ t : ZMod 2,
        (∀ y : Fin 7→Bool,row121 y=112→aff c y=t)→aff c (fun i=>x (idx121 i))=t) ∧
      (∀ c : Fin 5→ZMod 2,∀ t : ZMod 2,
        (∀ y : Fin 5→Bool,row169 y=91→aff c y=t)→aff c (fun i=>x (idx169 i))=t) := by
  refine ⟨globalWitness,?_,?_⟩
  · intro c t h
    have he : (fun i=>globalWitness (idx121 i))=x121 := funext global121
    rw [he]
    exact aff121_witness c t h
  · intro c t h
    have he : (fun i=>globalWitness (idx169 i))=x169 := funext global169
    rw [he]
    exact aff169_witness c t h

#print axioms all_affine_consistent
#print axioms quadratic_no_target
end QuadraticCertificate42
