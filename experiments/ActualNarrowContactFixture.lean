import ShortPoolForcedOmission
open scoped BigOperators
namespace Erdos287

/-- Actual common endpoint band for 149, 199 and neighboring
carriers 596=149*4 and 597=199*3. The row pool is just {3,4},
rather than {1,2,3,4}. -/
theorem actual_narrow_contact (A:Finset ℕ)
    (hA:A⊆Finset.Icc 505 707) (hg:gapSafe A 505 707)
    (hp:(∑ n∈A,Nat.lcmUpto 707/n)%149=0)
    (hq:(∑ n∈A,Nat.lcmUpto 707/n)%199=0) : False := by
  apply actual_band_contact A {149,199} 505 707 149 199 12 149 199 596
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hA hg (by decide) (by decide) (by decide) _ hp hq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  intro c hc
  have hh:=Finset.mem_Icc.mp hc
  change 3≤c ∧ c≤4 at hh
  obtain ⟨hlo,hhi⟩:=hh
  interval_cases c <;> decide
#print axioms actual_narrow_contact
end Erdos287
