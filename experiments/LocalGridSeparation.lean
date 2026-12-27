import CrossBlockGrid
open Classical
open scoped BigOperators
namespace Erdos287
/-- Two distinct terminal-grid masks cannot differ within any
three consecutive denominators above K. This is a statement
about the actual masks rather than arbitrary signed changes. -/
theorem terminal_masks_local_separation (A B:Finset ℕ) (a K:ℕ)
    (hK:0<K) (ha:K<a)
    (hA:(gridMass A).den∣K) (hB:(gridMass B).den∣K)
    (hbox:∀ n∈((A\B)∪(B\A)),a≤n∧n≤a+2):A=B:=by
  by_contra hne
  let S:Finset ℕ:=(A\B)∪(B\A)
  have hs:S.Nonempty:=by
    by_contra! h
    have he:S=∅:=h
    apply hne
    ext n
    have hn:n∉S:=by rw [he];simp
    simp [S] at hn
    tauto
  have hb:∀ n∈S,0<n∧a≤n∧n≤a+2:=by
    intro n hn
    have hh:=hbox n hn
    exact ⟨by omega,hh⟩
  exact local_signed_grid_obstruction S a K (fun n=>decide (n∈A)) hs hK ha hb
    (signed_difference_grid A B K hA hB)

/-- A synthetic example with one switched block: each mask is
gap-valid, but the change denominator 60 prevents simultaneous
membership of any common grid K not divisible by 60. -/
theorem local_mixed_switch_fixture :
    gapSafe ({3,4,6,7}:Finset ℕ) 3 7 ∧ gapSafe ({3,5,7}:Finset ℕ) 3 7 ∧
    (gridMass ({3,4,6,7}:Finset ℕ)-gridMass ({3,5,7}:Finset ℕ)).den=60:=by
  refine ⟨?_,?_,by decide +kernel⟩
  · refine ⟨by decide,by decide,?_⟩
    intro n hn hm
    interval_cases n <;> decide
  · refine ⟨by decide,by decide,?_⟩
    intro n hn hm
    interval_cases n <;> decide
#print axioms terminal_masks_local_separation
#print axioms local_mixed_switch_fixture
end Erdos287
