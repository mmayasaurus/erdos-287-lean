import AlternatingComponentFixture
open scoped BigOperators
namespace Erdos287

/-- Tight edges require opposite perturbation directions.
Induction transfers them across an entire path. -/
theorem tight_direction_alternates (v:ℕ→ℚ) (a n:ℕ)
    (hv:∀ j<n,v (a+j)+v (a+j+1)=0):
    ∀ j≤n,v (a+j)=(-1:ℚ)^j*v a:=by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hh:=hv j (by omega)
    rw [Nat.add_assoc] at hh
    have he:=ih (by omega)
    rw [pow_succ]
    linear_combination hh-he

/-- A nonzero direction that is zero at all representatives
and integral sites cannot survive on a union of tight paths. -/
theorem tight_component_direction_injective (n:ℕ) (F R:Finset ℕ)
    (r:ℕ→ℕ) (v:ℕ→ℚ)
    (hR:R⊆F)
    (hzero:∀ j<n,j∉F→v j=0)
    (hrep:∀ j∈R,v j=0)
    (hlink:∀ j∈F, j<n→j∉R→
      r j∈R ∧  (v j=v (r j)∨v j= -v (r j))):
    ∀ j<n,v j=0:=by
  intro j hj
  by_cases hf:j∈F
  · by_cases hr:j∈R
    · exact hrep j hr
    · obtain ⟨hr',he⟩:=hlink j hf hj hr
      rcases he with h|h <;> simp [h,hrep _ hr']
  · exact hzero j hj hf

#print axioms tight_direction_alternates
#print axioms tight_component_direction_injective
end Erdos287
