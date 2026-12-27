import RowEntropyProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open scoped BigOperators
namespace Erdos287

/-- A missing positive denominator strictly reduces entropy.
The lower bound is explicit even without enumerating the pool. -/
theorem missing_site_entropy_loss (U:Finset ℕ) (w:ℕ→ℚ) (n:ℕ)
    (hn:n∉U) (hw:∀ i∈U,0≤w i) (hp:0<w n) :
    Real.log (1+(1:ℝ)/2^U.card) ≤
      Real.log ((subsetValues (insert n U) w).card:ℝ) -
      Real.log ((subsetValues U w).card:ℝ) := by
  let a := (subsetValues U w).card
  let b := (subsetValues (insert n U) w).card
  have hab:a<b:=subset_values_strict_insert U w n hn hw hp
  have ha0:0<a:=by
    apply Finset.card_pos.mpr
    refine ⟨0,?_⟩
    exact Finset.mem_image.mpr ⟨∅,by simp,by simp⟩
  have ha:a≤2^U.card:=Finset.card_image_le.trans (by rw [Finset.card_powerset])
  have haR:(0:ℝ)<a:=by exact_mod_cast ha0
  have hbR:(0:ℝ)<b:=by exact_mod_cast (show 0<b by omega)
  have haR2:(a:ℝ)≤2^U.card:=by exact_mod_cast ha
  have habR:(a:ℝ)+1≤b:=by exact_mod_cast (show a+1≤b by omega)
  change Real.log (1+(1:ℝ)/2^U.card) ≤ Real.log (b:ℝ)-Real.log (a:ℝ)
  rw [←Real.log_div hbR.ne' haR.ne']
  apply Real.log_le_log (by positivity)
  have h1: (1:ℝ)/2^U.card ≤ 1/a := one_div_le_one_div_of_le haR haR2
  have h2: ((a:ℝ)+1)/a≤b/a := div_le_div_of_nonneg_right habR haR.le
  calc
    _ ≤ 1+1/(a:ℝ) := by linarith
    _ = ((a:ℝ)+1)/a := by field_simp
    _ ≤ _ := h2

/-- Entropy charging over an arbitrary finite recursive decomposition.
A lower bound on the number of marked leaves per internal-node
charge and an upper bound on its total entropy give a uniform
relative deficit. The analytic prime count supplies the charges,
not this algebraic lemma. -/
theorem entropy_leaf_charge {I:Type*} [DecidableEq I]
    (nodes:Finset I) (charge: I→ℝ) (s d K c δ:ℝ)
    (L:ℕ) (hK:0<K) (hc:0≤c) (hδ:0≤δ)
    (hs:s≤K*∑ i∈nodes,charge i)
    (hL:c*(∑ i∈nodes,charge i)≤(L:ℝ))
    (hd:δ*(L:ℝ)≤d) :
    (δ*c/K)*s≤d := by
  have h1: s/K≤∑ i∈nodes,charge i := (div_le_iff₀ hK).2 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hδ hc)
  have h3 := mul_le_mul_of_nonneg_left hL hδ
  calc
    _ = (δ*c)*(s/K) := by ring
    _ ≤ (δ*c)*(∑ i∈nodes,charge i) := h2
    _ = δ*(c*(∑ i∈nodes,charge i)) := by ring
    _ ≤ δ*(L:ℝ) := h3
    _ ≤ d := hd

/-- For exact factorized component counts the corresponding logarithms
add, hence losses of disjoint components add rather than overlap. -/
theorem factorized_entropy_deficit {I:Type*} [DecidableEq I]
    (P:Finset I) (A B:I→ℝ) (hA:∀ i∈P,0<A i) (hB:∀ i∈P,0<B i) :
    Real.log (∏ i∈P,A i)-Real.log (∏ i∈P,B i)=
      ∑ i∈P,(Real.log (A i)-Real.log (B i)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    have ha:∀ j∈P,0<A j:=fun j hj=>hA j (Finset.mem_insert_of_mem hj)
    have hb:∀ j∈P,0<B j:=fun j hj=>hB j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      Real.log_mul (hA i (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos ha).ne',
      Real.log_mul (hB i (Finset.mem_insert_self _ _)).ne' (Finset.prod_pos hb).ne',
      Finset.sum_insert hi,←ih ha hb]
    ring
#print axioms missing_site_entropy_loss
#print axioms entropy_leaf_charge
#print axioms factorized_entropy_deficit
end Erdos287

namespace Erdos287
/-- A local loss per unit of local entropy propagates down a finite
decomposition tree. Equal-height prime children are indexed by their
prime, so multiplicity is retained. Terminal children and the core
are charged locally, and only internal children are recursed into. -/
theorem recursive_local_entropy_deficit
    (children:ℕ→Finset ℕ) (height:ℕ→ℕ→ℕ)
    (s d localS localD:ℕ→ℝ) (c:ℝ) (hc:0≤c)
    (hdec:∀ n i,i∈children n→height n i<n)
    (hs:∀ n,s n=localS n+∑ i∈children n,s (height n i))
    (hd:∀ n,localD n+∑ i∈children n,d (height n i)≤d n)
    (hlocal:∀ n,c*localS n≤localD n) (n:ℕ) : c*s n≤d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hh : ∀ i∈children n,c*s (height n i)≤d (height n i) := fun i hi=>ih _ (hdec n i hi)
    calc
      _ = c*localS n+∑ i∈children n,c*s (height n i) := by rw [hs n,mul_add,Finset.mul_sum]
      _ ≤ localD n+∑ i∈children n,d (height n i) :=
        add_le_add (hlocal n) (Finset.sum_le_sum hh)
      _ ≤ d n := hd n

/-- The deficit per internal node can be checked via local leaf count
and charge alone, avoiding a count of the whole recursive tree. -/
theorem recursive_charged_entropy_deficit
    (children:ℕ→Finset ℕ) (height:ℕ→ℕ→ℕ)
    (s d localS localD charge:ℕ→ℝ) (L:ℕ→ℕ) (K c δ:ℝ)
    (hK:0<K) (hc:0≤c) (hδ:0≤δ)
    (hdec:∀ n i,i∈children n→height n i<n)
    (hs:∀ n,s n=localS n+∑ i∈children n,s (height n i))
    (hd:∀ n,localD n+∑ i∈children n,d (height n i)≤d n)
    (hS:∀ n,localS n≤K*charge n)
    (hL:∀ n,c*charge n≤(L n:ℝ))
    (hD:∀ n,δ*(L n:ℝ)≤localD n) (n:ℕ) :
    (δ*c/K)*s n≤d n := by
  apply recursive_local_entropy_deficit children height s d localS localD (δ*c/K)
    (div_nonneg (mul_nonneg hδ hc) hK.le) hdec hs hd
  intro m
  have hh := entropy_leaf_charge ({0}:Finset ℕ) (fun _=>charge m) (localS m)
    (localD m) K c δ (L m) hK hc hδ
  exact hh (by simpa using hS m) (by simpa using hL m) (hD m)
#print axioms recursive_local_entropy_deficit
#print axioms recursive_charged_entropy_deficit
end Erdos287
