import ActualRunCountMass
open scoped BigOperators
namespace Erdos287
/-- The analytic input is isolated as a finite exceptional-start budget.
The actual counterexample's separated runs then force two-sided
fixed-cardinality mass margins. -/
theorem prime_run_mass_margin (a M A K H r : ℕ) (ys : List ℕ)
    (hx : Counterexample (a::ys))
    (hm : (a::ys).getLast (by simp)=M)
    (hM : 20≤M) (hH : 0 < H) (hA : 7*M < 10*A)
    (hB : A+4*H*K≤M)
    (E : Finset ℕ)
    (hE : ∀ u, (A/2≤u ∧ u≤M) → (∀ p,u≤p → p≤u+H → ¬p.Prime) → u∈E)
    (hbudget : r*H+2*E.card≤K*H) :
    sizeMinMass a M (a::ys).length+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((M-1:ℕ):ℚ)*((M-2:ℕ):ℚ))≤1
      ∧ 1+
      ((∑ j : Fin r,min j.val (r-1-j.val):ℕ):ℚ)/(((M-1:ℕ):ℚ)*((M-2:ℕ):ℚ))≤sizeMaxMass a M (a::ys).length := by
  classical
  let xs := a::ys
  have hg := hx.2.2.1
  have hlast : (a::ys)[ys.length]'(by simp)=M := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hmax : ∀ d∈xs,d≤M := by
    intro d hd
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hd
    have hh := gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hspan := counterexample_endpoint_bounds a M ys hx hm
  have hmem : M∈xs := hm ▸ List.getLast_mem (by simp [xs])
  have ha : a < A := by omega
  have hr := prime_run_grid xs M A K H hx hmax hM hH hA hB
    ⟨a,by simp [xs],ha⟩ ⟨M,hmem,hB⟩ E hE
  have hr' : r*H≤(unitRunStarts xs.toFinset 0 M).card*H := by omega
  have hc : r≤(unitRunStarts xs.toFinset 0 M).card := Nat.le_of_mul_le_mul_right hr' hH
  have hp : ∀ d∈a::ys,0 < d := fun d hd=>by have := hx.2.1 d hd;omega
  have h := actual_run_count_mass a M ys r (hp a (by simp)) hp hg hm (by omega) hc
  have he := (unitSum_one_iff _ hp).mpr hx.2.2.2
  simpa only [he] using h
#print axioms prime_run_mass_margin
end Erdos287
