import CofactorGridTransfer
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def A1 : Finset ℕ := (Finset.Icc 278 780) \ {369,434,465}
def B1 : Finset ℕ := (Finset.Icc 278 780) \ {279,310,328,492,620,779}
def row31a : ℚ := -1/279-1/310+1/434+1/465-1/620
def row41a : ℚ := -1/328+1/369-1/492-1/779

theorem shared_grid_fixture_a :
    Nat.Prime 31 ∧ Nat.Prime 41 ∧ 780<31^2 ∧ 780<41^2 ∧
    (31:ℤ)∣(-140-126+90+84-63:ℤ) ∧
    (41:ℤ)∣(-171+152-114-72:ℤ) := by decide

theorem fixture_a_gaps : gapSafe A1 278 780 ∧ gapSafe B1 278 780 := by
  constructor <;> refine ⟨by decide,by decide,?_⟩ <;> intro i hl hh <;>
    simp [A1,B1] <;> omega

theorem fixture_a_mass : row31a=-1/252 ∧ row41a=-5/1368 := by norm_num [row31a,row41a]

/-- The shared cofactor grid forces a contradiction for an integer
    target even though the private LCMs are much larger than either prime. -/
theorem fixture_a_not_integer_target (t:ℚ) (ht:t.den∣1) :
    row31a+row41a≠t := by
  intro h
  obtain ⟨ha,hb⟩ := fixture_a_mass
  have hda : row31a.den∣1260 := by rw [ha]; exact (by decide +kernel)
  have hdb : row41a.den∣1368 := by rw [hb]; exact (by decide +kernel)
  have hm : |row31a|≤(5:ℚ)/278 := by rw [ha]; norm_num
  have hz := shared_grid_forces_zero row31a row41a t 1260 1368 1 278 5 h
    hda hdb ht (by decide) (by decide) hm (by decide)
  norm_num [row31a] at hz

def A2 : Finset ℕ := (Finset.Icc 123 466) \ {124,186,205,434}
def B2 : Finset ℕ := (Finset.Icc 123 466) \ {155,164,287,410,465}
def row41b : ℚ := -1/164+1/205-1/287-1/410
def row31b : ℚ := 1/124-1/155+1/186+1/434-1/465

theorem shared_grid_fixture_b :
    Nat.Prime 31 ∧ Nat.Prime 41 ∧ 466<31^2 ∧ 466<41^2 ∧
    (41:ℤ)∣(-35+28-20-14:ℤ) ∧
    (31:ℤ)∣(105-84+70+30-28:ℤ) := by decide

theorem fixture_b_gaps : gapSafe A2 123 466 ∧ gapSafe B2 123 466 := by
  constructor <;> refine ⟨by decide,by decide,?_⟩ <;> intro i hl hh <;>
    simp [A2,B2] <;> omega

theorem fixture_b_cancellation :
    row41b = -1/140 ∧ row31b=1/140 ∧ row41b+row31b=0 ∧
    row41b≠0 ∧ row31b≠0 := by norm_num [row41b,row31b]

#print axioms shared_grid_fixture_a
#print axioms fixture_a_gaps
#print axioms fixture_a_mass
#print axioms fixture_a_not_integer_target
#print axioms shared_grid_fixture_b
#print axioms fixture_b_gaps
#print axioms fixture_b_cancellation
end Erdos287
