module
public import UniformPatternFamily
@[expose] public section
namespace Erdos287
/-- Uniform pattern tables may be chained without re-enumerating any row. -/
theorem pattern_family_omission (xs : List Nat) (H c : Nat) (patterns : List (List Nat))
    (hH : 0<H) (hpat : quotientRow xs H∈patterns)
    (habs : ∀ row∈patterns,c∉row) : H*c∉xs := by
  intro h
  exact habs _ hpat ((quotientRow_mem xs H c hH).mpr h)

/-- Any collection of row certificates that omits adjacent positions
contradicts the dense gap rule if the list meets both sides. -/
theorem pattern_pair_exclusion (xs : List Nat) (H K c e : Nat) (P Q : List (List Nat))
    (hH : 0<H) (hK : 0<K) (hg : smallGaps xs)
    (hP : quotientRow xs H∈P) (hQ : quotientRow xs K∈Q)
    (hp : ∀ row∈P,c∉row) (hq : ∀ row∈Q,e∉row)
    (hadj : H*c+1=K*e)
    (hl : ∃ a∈xs,a≤H*c) (hr : ∃ b∈xs,K*e≤b) : False := by
  have h1 := pattern_family_omission xs H c P hH hP hp
  have h2 := pattern_family_omission xs K e Q hK hQ hq
  rw [←hadj] at h2 hr
  exact (interior_pair_present xs (H*c) hg hl hr).elim h1 h2
#print axioms pattern_pair_exclusion
end Erdos287
