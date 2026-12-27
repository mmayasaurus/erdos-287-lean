import ComponentVertexRank
open scoped BigOperators
namespace Erdos287
/-- Construct a two-sided perturbation respecting box and tight gap
constraints, provided every inactive inequality has enough slack.
The explicit slack margin avoids assumptions of compactness. -/
theorem gap_direction_perturb (n:ℕ) (x v:ℕ→ℚ) (eps:ℚ)
    (he:0<eps)
    (hx:∀ j<n,0≤x j∧x j≤1)
    (hg:∀ j, j+1<n→1≤x j+x (j+1))
    (hbox:∀ j<n,eps*|v j|≤min (x j) (1-x j))
    (hgap:∀ j, j+1<n→eps*|v j+v (j+1)|≤x j+x (j+1)-1):
    (∀ j<n,0≤x j+eps*v j∧x j+eps*v j≤1∧0≤x j-eps*v j∧x j-eps*v j≤1)∧
    (∀ j, j+1<n→1≤(x j+eps*v j)+(x (j+1)+eps*v (j+1)) ∧
      1≤(x j-eps*v j)+(x (j+1)-eps*v (j+1))):=by
  constructor
  · intro j hj
    have hb:=hbox j hj
    have hl:=mul_le_mul_of_nonneg_left (neg_abs_le (v j)) he.le
    have hr:=mul_le_mul_of_nonneg_left (le_abs_self (v j)) he.le
    have h1:=hb.trans (min_le_left _ _)
    have h2:=hb.trans (min_le_right _ _)
    constructor
    · linarith
    · refine ⟨by linarith,by linarith,by linarith⟩
  · intro j hj
    have hb:=hgap j hj
    have hl:=mul_le_mul_of_nonneg_left (neg_abs_le (v j+v (j+1))) he.le
    have hr:=mul_le_mul_of_nonneg_left (le_abs_self (v j+v (j+1))) he.le
    constructor <;> nlinarith
#print axioms gap_direction_perturb
end Erdos287
