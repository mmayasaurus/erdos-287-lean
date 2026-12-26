import OneSidedLogThreshold
open scoped BigOperators
namespace Erdos287

/-- This upper-half prime contact uses a four-cofactor row, not just
the familiar prime/half-prime pair. -/
theorem one_sided_163_164 (A:Finset ℕ) (a:ℕ)
    (ha:0<a) (hap:a≤163) (hA:A⊆Finset.Icc a 164) (hg:gapSafe A a 164)
    (hp:(∑ n∈A,Nat.lcmUpto 164/n)%163=0)
    (hq:(∑ n∈A,Nat.lcmUpto 164/n)%41=0) : False := by
  apply one_sided_prime_contact A a 164 163 41 (by decide +kernel) (by decide +kernel)
    hap (by decide) (by decide) (by decide) (by decide) (by decide) ha hA hg _ hp hq
  decide +kernel

theorem four_cofactor_numerator : (∑ c∈Finset.Icc 1 4,Nat.lcmUpto 4/c)=25 := by decide +kernel
#print axioms one_sided_163_164
#print axioms four_cofactor_numerator
end Erdos287
