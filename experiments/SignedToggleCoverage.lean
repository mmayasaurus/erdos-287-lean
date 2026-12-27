import EvenReserveExactTarget
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Toggle sites already occupied with negative signs; unoccupied
sites contribute positive signs. Arbitrary initial occupancy only
translates the complete subset-residue menu. -/
theorem signed_toggle_full_coverage {G:Type*} [AddCommGroup G]
    (J A:Finset ℕ) (w:ℕ→G) (hA:A⊆J)
    (hfull:∀ r:G,∃ S⊆J,∑ j∈S,w j=r) :
    ∀ r:G,∃ T⊆J,(∑ j∈T\A,w j)-(∑ j∈T∩A,w j)=r := by
  classical
  intro r
  obtain ⟨S,hS,hs⟩:=hfull (r+∑ j∈A,w j)
  let T:=(S\A)∪(A\S)
  have ht:T⊆J:=Finset.union_subset (Finset.sdiff_subset.trans hS) (Finset.sdiff_subset.trans hA)
  have he:T\A=S\A:=by ext j;simp [T];tauto
  have hf:T∩A=A\S:=by ext j;simp [T];tauto
  refine ⟨T,ht,?_⟩
  rw [he,hf]
  have h1:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=S) (s₂:=A))
  have h2:=Finset.sum_sdiff (f:=w) (Finset.inter_subset_left (s₁:=A) (s₂:=S))
  have h3:S\(S∩A)=S\A:=by ext j;simp
  have h4:A\(A∩S)=A\S:=by ext j;simp
  rw [h3,hs] at h1
  rw [h4,Finset.inter_comm A S] at h2
  calc
    _=(∑ j∈S\A,w j)+(∑ j∈S∩A,w j)-((∑ j∈A\S,w j)+(∑ j∈S∩A,w j)):=by abel
    _=r:=by rw [h1,h2];abel

/-- For two disjoint protected pools, changing even sites in one
does not touch a site or either neighbor in the other. -/
theorem independent_even_pools (A B:Finset ℕ) (hd:Disjoint A B)
    (ha:∀ d∈A,d%2=0) (hb:∀ d∈B,d%2=0) :
    ∀ n∈A,n∉B∧n+1∉B∧(0<n→n-1∉B) := by
  intro n hn
  refine ⟨fun h=>Finset.disjoint_left.mp hd hn h,?_,?_⟩
  · intro h
    have hh:=hb _ h
    have hh':=ha _ hn
    omega
  · intro hn0 h
    have hh:=hb _ h
    have hh':=ha _ hn
    omega

/-- Averaging a bad-incidence count over admissible multipliers.
A small global budget guarantees at least one multiplier with
a large surviving small-prime menu. -/
theorem protected_multiplier_average (S L:Finset ℕ) (bad:ℕ→ℕ→Prop)
    [DecidableRel bad] (hS:S.Nonempty) (B:ℕ)
    (hbudget:∑ s∈S,(L.filter (bad s)).card≤S.card*B):
    ∃ s∈S,(L.filter (fun l=>¬bad s l)).card+B≥L.card := by
  classical
  by_contra! hn
  have hh:∀ s∈S,B<(L.filter (bad s)).card:=by
    intro s hs
    have he:=Finset.card_filter_add_card_filter_not (s:=L) (p:=bad s)
    have hlt:=hn s hs
    omega
  have hpos:∑ _s∈S,B<∑ s∈S,(L.filter (bad s)).card:=
    Finset.sum_lt_sum_of_nonempty hS hh
  simp at hpos
  omega

/-- If every repair toggles at most K sites in the common physical
interval, the change in mass is uniformly bounded. -/
theorem bounded_toggle_mass (A B:Finset ℕ) (a K:ℕ) (ha:0<a)
    (hA:∀ n∈A,a≤n) (hB:∀ n∈B,a≤n) (hcard:A.card+B.card≤K):
    |gridMass A-gridMass B|≤(K:ℚ)/a := by
  have haR:(0:ℚ)<a:=by exact_mod_cast ha
  have hmass:∀ S:Finset ℕ,(∀ n∈S,a≤n)→0≤gridMass S∧gridMass S≤(S.card:ℚ)/a:=by
    intro S h
    unfold gridMass
    refine ⟨Finset.sum_nonneg (by intros;positivity),?_⟩
    calc
      _≤∑ _n∈S,(1:ℚ)/a:=by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_left (by norm_num) haR (by exact_mod_cast h n hn)
      _=_:=by simp [div_eq_mul_inv]
  have hhA:=hmass A hA
  have hhB:=hmass B hB
  have hc:(A.card:ℚ)+(B.card:ℚ)≤K:=by exact_mod_cast hcard
  rw [abs_le]
  constructor
  · have hb:(B.card:ℚ)/a≤K/a:=div_le_div_of_nonneg_right (by linarith) haR.le
    linarith
  · have hb:(A.card:ℚ)/a≤K/a:=div_le_div_of_nonneg_right (by linarith) haR.le
    linarith
#print axioms signed_toggle_full_coverage
#print axioms independent_even_pools
#print axioms protected_multiplier_average
#print axioms bounded_toggle_mass
end Erdos287
