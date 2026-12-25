import BooleanCycleExact
import Mathlib.Tactic
/-! Three arbitrarily long internally disjoint paths can be reduced exactly
to their three binary endpoint contacts at each branching node. -/
abbrev TriBits := Fin 3 → Bool
def ThetaFeasible (A B : TriBits→Prop) (paths : Fin 3→List Rel2) : Prop :=
    ∃ x y, A x ∧ B y ∧ ∀ i, pathWitness (paths i) (x i) (y i)
theorem theta_interface_exact (A B : TriBits→Prop) (paths : Fin 3→List Rel2) :
    ThetaFeasible A B paths ↔
      ∃ x y, A x ∧ B y ∧ ∀ i, path2 (paths i) (x i) (y i)=true := by
  simp only [ThetaFeasible,path2_exact]
def decodeTri (m : Fin 8) : TriBits := fun i => m.val.testBit i.val
theorem decodeTri_surjective : Function.Surjective decodeTri := by decide +kernel
def thetaCheck (A B : TriBits→Bool) (paths : Fin 3→List Rel2) : Bool :=
    decide (∃ x y : Fin 8, A (decodeTri x)=true ∧ B (decodeTri y)=true ∧
      ∀ i, path2 (paths i) (decodeTri x i) (decodeTri y i)=true)
theorem theta_interface_check (A B : TriBits→Bool) (paths : Fin 3→List Rel2) :
    thetaCheck A B paths=true ↔
      ThetaFeasible (fun x => A x=true) (fun y=>B y=true) paths := by
  rw [theta_interface_exact]
  simp only [thetaCheck,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨decodeTri x,decodeTri y,hx,hy,h⟩
  · rintro ⟨x,y,hx,hy,h⟩
    obtain ⟨a,ha⟩ := decodeTri_surjective x
    obtain ⟨b,hb⟩ := decodeTri_surjective y
    exact ⟨a,b,by simpa [ha] using hx,by simpa [hb] using hy,by simpa [ha,hb] using h⟩
#print axioms theta_interface_exact
#print axioms theta_interface_check
