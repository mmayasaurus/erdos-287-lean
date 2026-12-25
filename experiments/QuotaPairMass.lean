module
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

def selected {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι→ℚ) (i : ι) : ℚ :=
  if i∈S then w i else 0

/-- Each covered pair contributes its later endpoint's reciprocal
plus at least the incremental cost if its earlier endpoint is selected. -/
theorem adjacent_pair_increment (d : ℕ) (hd : 0<d) (x y : Bool)
    (hg : x=true∨y=true) :
    1/(d+1:ℚ)+(if x then 1/((d:ℚ)*(d+1)) else 0) ≤
      (if x then 1/(d:ℚ) else 0)+(if y then 1/(d+1:ℚ) else 0) := by
  have hp : (0:ℚ)<d := by exact_mod_cast hd
  have he : 1/(d+1:ℚ)+1/((d:ℚ)*(d+1))=1/(d:ℚ) := by
    field_simp
    <;> ring
  cases x <;> cases y <;> simp_all
  positivity

/-- In a mandatory row R, if at least r sites are selected, then
at least r minus the number of non-early sites lie in early positions. -/
theorem quota_early_count {ι : Type*} [DecidableEq ι] (S R E : Finset ι) (r : ℕ)
    (hr : r≤(S∩R).card) :
    r-(R\E).card≤(S∩R∩E).card := by
  have hsub : S∩R∩E⊆S∩R := inter_subset_left
  have hsplit := card_sdiff_add_card_eq_card hsub
  have hrest : (S∩R)\(S∩R∩E)⊆R\E := by
    intro i hi
    simp only [mem_sdiff,mem_inter] at hi ⊢
    tauto
  have h := card_le_card hrest
  omega

/-- Weighted version: a minimum quota on early selected sites costs
at least that quota times a uniform lower bound for each increment. -/
theorem quota_increment_bound {ι : Type*} [DecidableEq ι] (S R E : Finset ι)
    (w : ι→ℚ) (r : ℕ) (c : ℚ) (hc : 0≤c)
    (hr : r≤(S∩R).card) (hw : ∀ i∈R∩E,c≤w i) :
    (r-(R\E).card:ℕ)*c≤∑ i∈S∩R∩E,w i := by
  have hq := quota_early_count S R E r hr
  have hq' : ((r-(R\E).card:ℕ):ℚ)≤((S∩R∩E).card:ℚ) := by exact_mod_cast hq
  calc
    _≤((S∩R∩E).card:ℚ)*c := mul_le_mul_of_nonneg_right hq' hc
    _=∑ _i∈S∩R∩E,c := by simp
    _≤∑ i∈S∩R∩E,w i := by
      apply sum_le_sum
      intro i hi
      exact hw i (mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).2,(mem_inter.mp hi).2⟩)

/-- Sum the independent early-site quota charges over an arbitrary
finite family of disjoint rows without double counting. -/
theorem quota_disjoint_increment {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset κ) (S E : Finset ι) (R : κ→Finset ι)
    (w : ι→ℚ) (r : κ→ℕ) (c : κ→ℚ)
    (hdis : ∀ i∈I,∀ j∈I,i≠j→Disjoint (R i) (R j))
    (hc : ∀ i∈I,0≤c i) (hr : ∀ i∈I,r i≤(S∩R i).card)
    (hw : ∀ i∈I,∀ j∈R i∩E,c i≤w j)
    (hn : ∀ j∈S∩E,0≤w j) :
    (∑ i∈I,((r i-(R i\E).card:ℕ):ℚ)*c i)≤∑ j∈S∩E,w j := by
  classical
  let Q := fun i=>S∩R i∩E
  have hQ : ∀ i∈I,∀ j∈I,i≠j→Disjoint (Q i) (Q j) := by
    intro i hi j hj hij
    exact (hdis i hi j hj hij).mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  have hU : I.biUnion Q⊆S∩E := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩
  calc
    _≤∑ i∈I,∑ j∈Q i,w j := sum_le_sum (fun i hi=>quota_increment_bound S (R i) E w (r i) (c i) (hc i hi) (hr i hi) (hw i hi))
    _=∑ j∈I.biUnion Q,w j := (sum_biUnion hQ).symm
    _≤_ := sum_le_sum_of_subset_of_nonneg hU (fun j hj _=>hn j hj)

/-- A baseline bound plus the certified quota increment gives a
global lower bound on any total dominating their sum. -/
theorem quota_add_baseline (I : Finset ℕ) (q : ℕ→ℚ) (base extra total : ℚ)
    (hq : (∑ i∈I,q i)≤extra) (ht : base+extra≤total) :
    base+(∑ i∈I,q i)≤total := by linarith

#print axioms quota_add_baseline
#print axioms quota_disjoint_increment
#print axioms adjacent_pair_increment
#print axioms quota_early_count
#print axioms quota_increment_bound
end Erdos287
