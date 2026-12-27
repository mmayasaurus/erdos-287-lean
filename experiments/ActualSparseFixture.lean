import ActualSparseRows
open scoped BigOperators
namespace Erdos287
/-- A dimension-free sparse occupancy example with H=20 and
r=3: p=2003 rules out selected support of size 1,2,3. -/
theorem sparse_occupancy_2003 (S:Finset ℕ)
    (hS:∀ n∈S,0<n∧n≤40060) (hg:(gridMass S).den∣1)
    (hn:∃ n∈S,2003∣n):
    3<(maxPowerCofactors S 2003 1).card:=by
  exact actual_positive_occupancy_lower S 40060 2003 1 1 3
    (by decide +kernel) (by decide) hS (by decide) hg (by decide) (by decide +kernel)
    (by simpa using hn)

/-- Four actual changed carriers with distinct cofactors and
exact harmonic pair equality can occur even at very large p.
The theorem must preserve these neutral changes, not outlaw them. -/
theorem exact_four_carrier_fixture :
    signedGridMass ({50003*5,50003*6,50003*10,50003*15}:Finset ℕ)
      (fun n=>n=50003*5 || n=50003*15)=0:=by decide +kernel
#print axioms sparse_occupancy_2003
#print axioms exact_four_carrier_fixture
end Erdos287
