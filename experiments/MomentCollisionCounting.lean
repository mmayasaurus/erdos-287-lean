import Mathlib.Tactic
open scoped BigOperators
namespace MomentCollisionCounting

/-- Attach arbitrary finite-valued moment quotas to a mass map.
If their total capacity is less than the number of configurations,
two configurations have equal mass and all recorded moments. -/
theorem collision_with_quotas {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (mass : X→Y) (quota : X→Z)
    (h : Fintype.card Y * Fintype.card Z < Fintype.card X) :
    ∃ x y, x≠y ∧ mass x=mass y ∧ quota x=quota y := by
  classical
  by_contra hn
  push_neg at hn
  have hinj : Function.Injective (fun x => (mass x,quota x)) := by
    intro a b he
    by_contra hab
    exact hn a b hab (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod] at hc
  omega

/-- The finite capacity of s recorded digits bounded by K. -/
theorem power_quota_capacity (s K : ℕ) :
    Fintype.card (Fin s → Fin (K+1)) = (K+1)^s := by simp

/-- Exact collision criterion for a cube with k independent switches and
s bounded quotas; no assumption of independent quotas. -/
theorem cube_collision_with_quotas (k s K R : ℕ)
    (mass : (Fin k→Bool)→Fin R)
    (quota : (Fin k→Bool)→(Fin s→Fin (K+1)))
    (h : R*(K+1)^s < 2^k) :
    ∃ x y, x≠y ∧ mass x=mass y ∧ quota x=quota y := by
  apply collision_with_quotas mass quota
  simpa [Fintype.card_fun] using h

#print axioms collision_with_quotas
#print axioms cube_collision_with_quotas
end MomentCollisionCounting
