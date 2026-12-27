import AnchorMinIncrement
import SurplusBudget
open scoped BigOperators
namespace Erdos287

noncomputable def anchorMarginal (a b n j : ℕ) : ℚ :=
  1/((a+2*(b-a-(n-1)-j)-1:ℕ):ℚ)

theorem anchor_mass_marginal_sum (a b n r : ℕ)
    (hn : 0<n) (hlo : a+n-1≤b) (hhi : b≤a+2*(n-1))
    (hr : r≤b-a-(n-1)) :
    sizeMinMass a b (n+r) =
    sizeMinMass a b n+∑ j∈Finset.range r,anchorMarginal a b n j := by
  have ht : b-a-(n-1)<n := by omega
  induction r with
  | zero => simp
  | succ r ih =>
    have hrec := ih (by omega)
    have hstep := min_mass_card_increment a b (n+r) (b-a-(n-1)-r)
      (by omega) (by omega) (by omega) (by omega)
    rw [show n+(r+1)=n+r+1 by omega,hstep,hrec,Finset.sum_range_succ]
    unfold anchorMarginal
    ring

theorem anchor_marginal_strict (a b n i j : ℕ)
    (ha : 0<a) (hij : i<j) (hj : j<b-a-(n-1)) :
    anchorMarginal a b n i<anchorMarginal a b n j := by
  unfold anchorMarginal
  apply one_div_lt_one_div_of_lt
  · exact_mod_cast (show 0<a+2*(b-a-(n-1)-j)-1 by omega)
  · exact_mod_cast (show a+2*(b-a-(n-1)-j)-1<a+2*(b-a-(n-1)-i)-1 by omega)

/-- The sum of local exact lower masses is equal to the base cost
plus the marginal costs of all additional terms. -/
theorem anchor_marginal_global {I : Type*} [DecidableEq I]
    (J : Finset I) (a b n r : I→ℕ)
    (hn : ∀ i∈J,0<n i)
    (hlo : ∀ i∈J,a i+n i-1≤b i)
    (hhi : ∀ i∈J,b i≤a i+2*(n i-1))
    (hr : ∀ i∈J,r i≤b i-a i-(n i-1)) :
    (∑ i∈J,sizeMinMass (a i) (b i) (n i+r i)) =
      (∑ i∈J,sizeMinMass (a i) (b i) (n i))+
      ∑ i∈J,∑ j∈Finset.range (r i),anchorMarginal (a i) (b i) (n i) j := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact anchor_mass_marginal_sum (a i) (b i) (n i) (r i)
    (hn i hi) (hlo i hi) (hhi i hi) (hr i hi)

#print axioms anchor_mass_marginal_sum
#print axioms anchor_marginal_strict
#print axioms anchor_marginal_global
end Erdos287
