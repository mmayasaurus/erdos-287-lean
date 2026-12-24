module
public import ExactMassCollision
@[expose] public section
namespace Erdos287
def momentsA : List ℕ := [9000,9054,9090,9108,10020,10040,10080,10140,12024,12048,12096,12168,15000,15090,15150,15180,18000,18108,18180,18216,20040,20080,20160,20280]
def momentsB : List ℕ := [9018,9036,9072,9126,10000,10060,10100,10120,12000,12072,12120,12144,15030,15060,15120,15210,18036,18072,18144,18252,20000,20120,20200,20240]

/-- A stronger fixed moment collision between independent omitted sets.
All sites lie strictly inside [8000,21000]. -/
theorem moment_collision_fixture :
    momentsA ≠ momentsB ∧
    momentsA.length = 24 ∧ momentsB.length = 24 ∧
    momentsA.sum = momentsB.sum ∧
    (momentsA.map (fun n => n^2)).sum = (momentsB.map (fun n => n^2)).sum ∧
    unitSum momentsA = unitSum momentsB ∧
    momentsA.Pairwise (fun a b => a+2 ≤ b) ∧
    momentsB.Pairwise (fun a b => a+2 ≤ b) ∧
    (momentsA.all (fun i => 8000 < i && i < 21000)) = true ∧
    (momentsB.all (fun i => 8000 < i && i < 21000)) = true := by
  decide +kernel
/-- The eight-scale partition balances the first two moments
for arbitrary starting point and stride. -/
theorem eight_scale_balance (m d : ℕ) :
    (m + (m+3*d) + (m+5*d) + (m+6*d)) =
      ((m+d) + (m+2*d) + (m+4*d) + (m+7*d)) ∧
    m^2 + (m+3*d)^2 + (m+5*d)^2 + (m+6*d)^2 =
      (m+d)^2 + (m+2*d)^2 + (m+4*d)^2 + (m+7*d)^2 := by
  constructor <;> ring

#print axioms eight_scale_balance
#print axioms moment_collision_fixture
end Erdos287
