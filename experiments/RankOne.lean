module
public import OffsetPolynomial
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace Erdos287

/-- A rank-one diagonal eigenvector equation on a list of offsets,
    expressed pointwise to avoid importing matrix infrastructure. -/
def rankOneEigen (xs : List Nat) (t : Nat) (v : Nat → Rat) : Prop :=
  ∀ d ∈ xs, (t+d:Nat) * v d = (xs.map v).sum

theorem unitSum_rankOne (xs : List Nat) (t : Nat)
    (hp : ∀ d ∈ xs, 0<d+t) :
    unitSum (xs.map (·+t))=1 ↔
    ∃ v : Nat → Rat, (xs.map v).sum=1 ∧ rankOneEigen xs t v := by
  constructor
  · intro h
    let v : Nat→Rat := fun d => 1/((d+t:Nat):Rat)
    have hv : (xs.map v).sum=1 := by
      simpa [v,unitSum,List.map_map,Function.comp_def] using h
    refine ⟨v,hv,?_⟩
    intro d hd
    rw [hv]
    have hden : ((d+t:Nat):Rat) ≠ 0 := by exact_mod_cast (hp d hd).ne'
    dsimp [v]
    rw [Nat.add_comm t d]
    field_simp
  · rintro ⟨v,hv,he⟩
    have hh : ∀ d ∈ xs, v d=1/((d+t:Nat):Rat) := by
      intro d hd
      have h := he d hd
      rw [hv,Nat.add_comm t d] at h
      have hden : ((d+t:Nat):Rat) ≠ 0 := by exact_mod_cast (hp d hd).ne'
      apply (eq_div_iff hden).2
      rw [mul_comm]
      exact h
    unfold unitSum
    rw [List.map_map]
    have hm : (xs.map v) = xs.map ((fun a : Nat => (1:Rat)/(a:Rat)) ∘ (·+t)) :=
      List.map_congr_left hh
    rwa [← hm]

#print axioms unitSum_rankOne
end Erdos287
