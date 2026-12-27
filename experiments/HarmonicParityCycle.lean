import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Even without the parameterization, reducing the harmonic identity
modulo two proves at most one odd site. -/
theorem harmonic_three_parity (x y z : ℕ) (he : x*(y+z)=y*z) :
    ¬ (Odd x∧Odd y) ∧ ¬ (Odd x∧Odd z) ∧ ¬ (Odd y∧Odd z) := by
  have hm := congrArg (fun n:ℕ=>n%2) he
  rw [Nat.mul_mod x (y+z),Nat.add_mod y z,Nat.mul_mod y z] at hm
  simp only [Nat.odd_iff]
  have hx : x%2<2 := Nat.mod_lt _ (by decide)
  have hy : y%2<2 := Nat.mod_lt _ (by decide)
  have hz : z%2<2 := Nat.mod_lt _ (by decide)
  interval_cases x%2 <;> interval_cases y%2 <;> interval_cases z%2 <;> simp_all

/-- Each cyclic contact contributes exactly one odd endpoint, so if
each block provides at most one odd endpoint, no block can supply
zero. This is the finite conservation argument behind SCC parity. -/
theorem cycle_parity_conservation {I:Type*} [Fintype I] [DecidableEq I]
    (inParity outParity : I→ℕ) (next : Equiv.Perm I)
    (hblock : ∀ i,inParity i+outParity i≤1)
    (hcontact : ∀ i,outParity i+inParity (next i)=1) :
    ∀ i,inParity i+outParity i=1 := by
  classical
  have hsum := Finset.sum_congr rfl (fun i (_:i∈(Finset.univ:Finset I))=>hcontact i)
  rw [Finset.sum_add_distrib] at hsum
  have hp : (∑ i,inParity (next i))=∑ i,inParity i := Equiv.sum_comp next inParity
  rw [hp] at hsum
  simp at hsum
  intro j
  have hj := hblock j
  have hb := Finset.sum_le_sum (fun i (_:i∈Finset.univ.erase j)=>hblock i)
  have he := Finset.add_sum_erase (Finset.univ:Finset I) (fun i=>inParity i+outParity i) (Finset.mem_univ j)
  rw [Finset.sum_add_distrib] at he
  have hcard : (Finset.univ.erase j).card=Fintype.card I-1:=by simp
  simp only [Finset.sum_const,smul_eq_mul,mul_one,hcard] at hb
  rw [Finset.sum_add_distrib] at hb
  rw [Finset.sum_add_distrib] at he
  have hpos : 0<Fintype.card I:=Fintype.card_pos_iff.mpr ⟨j⟩
  omega

theorem same_entry_parity {I:Type*} [Fintype I] [DecidableEq I]
    (inp outp : I→ℕ) (next:Equiv.Perm I)
    (hblock : ∀ i,inp i+outp i≤1)
    (hcontact : ∀ i,outp i+inp (next i)=1) :
    ∀ i,inp (next i)=inp i := by
  intro i
  have h := cycle_parity_conservation inp outp next hblock hcontact i
  have h2 := hcontact i
  omega

#print axioms harmonic_three_parity
#print axioms cycle_parity_conservation
#print axioms same_entry_parity
end Erdos287
