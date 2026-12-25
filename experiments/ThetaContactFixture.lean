import Mathlib.Tactic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-! Geometric obstruction to a cactus decomposition. This fixture
does not assert feasibility of any reciprocal target. -/
def thetaStarts : List ℕ := [8005,9606,11207,11823,12009,18015,28020]
def thetaPrimes : List ℕ := [1601,4003,467,739,563,1201]
theorem theta_contacts :
    (∀ p ∈ thetaPrimes, Nat.Prime p ∧ 60000 < p*p) ∧
    (∀ d ∈ thetaStarts, 8000≤d ∧ d+1≤30000) ∧
    8005=1601*5 ∧ 8006=4003*2 ∧
    9606=1601*6 ∧ 9607=739*13 ∧
    11207=1601*7 ∧ 11208=467*24 ∧
    11823=563*21 ∧ 11824=739*16 ∧
    12009=4003*3 ∧ 12010=1201*10 ∧
    18015=1201*15 ∧ 18016=563*32 ∧
    28020=467*60 ∧ 28021=4003*7 := by
  simp only [thetaPrimes,thetaStarts,List.mem_cons,List.not_mem_nil,or_false]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · intro d hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · norm_num
#print axioms theta_contacts
