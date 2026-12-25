import NonlinearParity42
import Mathlib.Tactic
open scoped BigOperators
namespace ConvexMassBarrier42
open NonlinearParity42
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
def active : Finset (Fin 42) := {2,5,9,15,20,21,24,29,41}
def fixedValue (i : Fin 42) : ℚ := if i=20 then 0 else if i=21 ∨ i=41 then 1 else 1/2
def low : ℚ := (base:ℚ)+∑ i∈active,(w i:ℚ)*fixedValue i
def room : ℚ := ∑ i∈Finset.univ \ active,(w i:ℚ)
def r : ℚ := ((D:ℚ)-low)/room
def x (i : Fin 42) : ℚ := if i∈active then fixedValue i else r

theorem r_interior : 0<r ∧ r<1 := by decide +kernel
theorem all_in_box : ∀ i : Fin 42,0≤x i ∧ x i≤1 := by decide +kernel
theorem exact_mass : (base:ℚ)+(∑ i,(w i:ℚ)*x i)=(D:ℚ) := by decide +kernel

def mask121a : Fin 7→Bool := fun i=> (90:ℕ).testBit i.val
def mask121b : Fin 7→Bool := fun i=> (109:ℕ).testBit i.val
def mask169a : Fin 5→Bool := fun i=> (17:ℕ).testBit i.val
def mask169b : Fin 5→Bool := fun i=> (22:ℕ).testBit i.val
def bit (a : Bool) : ℚ := if a then 1 else 0

theorem valid_mixtures :
    row121 mask121a=112 ∧ row121 mask121b=112 ∧
    row169 mask169a=91 ∧ row169 mask169b=91 := by decide +kernel
theorem mixture121 : ∀ i : Fin 7,
    x (idx121 i)=(bit (mask121a i)+bit (mask121b i))/2 := by decide +kernel
theorem mixture169 : ∀ i : Fin 5,
    x (idx169 i)=(bit (mask169a i)+bit (mask169b i))/2 := by decide +kernel

/-- Every rational linear inequality valid on a row menu holds on
its two-point mixture. -/
theorem mixture_linear {ι : Type*} [Fintype ι] (a b : ι→ℚ) (w : ι→ℚ) (t : ℚ)
    (ha : (∑ i,w i*a i)≤t) (hb : (∑ i,w i*b i)≤t) :
    (∑ i,w i*((a i+b i)/2))≤t := by
  have he : (∑ i,w i*((a i+b i)/2))=((∑ i,w i*a i)+(∑ i,w i*b i))/2 := by
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he]
  linarith

theorem all_linear121 (w : Fin 7→ℚ) (t : ℚ)
    (h : ∀ b : Fin 7→Bool,row121 b=112→(∑ i,w i*bit (b i))≤t) :
    (∑ i,w i*x (idx121 i))≤t := by
  simp_rw [mixture121]
  exact mixture_linear _ _ w t (h _ valid_mixtures.1) (h _ valid_mixtures.2.1)
theorem all_linear169 (w : Fin 5→ℚ) (t : ℚ)
    (h : ∀ b : Fin 5→Bool,row169 b=91→(∑ i,w i*bit (b i))≤t) :
    (∑ i,w i*x (idx169 i))≤t := by
  simp_rw [mixture169]
  exact mixture_linear _ _ w t (h _ valid_mixtures.2.2.1) (h _ valid_mixtures.2.2.2)

theorem shared_product_conflict :
    (bit (mask121a 0)*bit (mask121a 1)+bit (mask121b 0)*bit (mask121b 1))/2=0 ∧
    (bit (mask169a 1)*bit (mask169a 2)+bit (mask169b 1)*bit (mask169b 2))/2=1/2 := by decide +kernel
#print axioms all_linear121
#print axioms all_linear169
#print axioms exact_mass
#print axioms shared_product_conflict
end ConvexMassBarrier42
