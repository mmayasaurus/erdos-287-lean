import CarryFirstFractionalCut
open scoped BigOperators
namespace Erdos287

/-- Two long alternating components can be compressed into just
two quotient tests; no assumption of integral earlier components
is needed in the final result. -/
def runFixtureW (i:ℕ):ℕ:=2520/(i+2)
def runFixtureX (s t:ℚ) (i:ℕ):ℚ:=
  if i=0∨i=5∨i=8 then 1 else
  if i=1∨i=3 then s else if i=2∨i=4 then 1-s else
  if i=6 then t else 1-t

theorem run_fixture_two_checks (s t:ℚ)
    (h1:carryInteger (∑ j∈Finset.range 9,((runFixtureW j/runFixtureW 1:ℕ):ℚ)*runFixtureX s t j))
    (h2:carryInteger (∑ j∈Finset.range 9,((runFixtureW j/runFixtureW 6:ℕ):ℚ)*runFixtureX s t j)):
    ∀ i<9,carryInteger (runFixtureX s t i):=by
  let R:Finset ℕ:={1,6}
  let r:ℕ→ℕ:=fun i=>if i<5 then 1 else 6
  apply representative_carry_recovery 9 runFixtureW (runFixtureX s t) R r
    (fun i hi=>(show ∀ i∈Finset.range 9,0<runFixtureW i from by decide +kernel) i (Finset.mem_range.mpr hi))
  · intro i hi j hj hij
    exact (show ∀ i∈Finset.range 9,∀ j∈Finset.range 9,i < j → runFixtureW j<runFixtureW i from by decide +kernel) i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj) hij
  · decide +kernel
  · intro i hi hnot
    interval_cases i
    · exact Or.inl ⟨1,by norm_num [runFixtureX]⟩
    · exact False.elim (hnot (by decide))
    · right;norm_num [runFixtureX,R,r]
    · right;norm_num [runFixtureX,R,r]
    · right;norm_num [runFixtureX,R,r]
    · exact Or.inl ⟨1,by norm_num [runFixtureX]⟩
    · exact False.elim (hnot (by decide))
    · right;norm_num [runFixtureX,R,r]
    · exact Or.inl ⟨1,by norm_num [runFixtureX]⟩
  · intro i hi
    have hi':i=1∨i=6:=by simpa [R] using hi
    rcases hi' with rfl|rfl <;> assumption

#print axioms run_fixture_two_checks
end Erdos287
