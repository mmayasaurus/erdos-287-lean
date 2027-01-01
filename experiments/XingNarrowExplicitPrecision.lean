import XingNarrowRobustRigid
namespace Erdos287
open scoped BigOperators
theorem xing_narrow_explicit_precision (S T:Finset ℤ) (L W R:ℕ)
    (hL:0<L) (hW:1≤W)
    (hS:∀ x∈S,0≤x∧x≤(W:ℤ)) (hT:∀ x∈T,0≤x∧x≤(W:ℤ))
    (hSc:S.card≤R) (hTc:T.card≤R)
    (hsize:2*R*W^(R+1)<L)
    (he:|(∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x))|≤1/(2*(L:ℚ)^(R+1))):
    S=T := by
  let ε:ℚ:=1/(2*(L:ℚ)^(R+1))
  have hLq:(0:ℚ)<L:=by exact_mod_cast hL
  have hWq:(1:ℚ)≤W:=by exact_mod_cast hW
  have hL1:(1:ℚ)≤L:=by exact_mod_cast (show 1≤L by omega)
  apply xing_narrow_robust_rigid S T L W R ε hL (by dsimp [ε];positivity) hS hT hSc hTc he
  intro j hj
  have h1:(L:ℚ)^(j+1)*ε≤1/2:=by
    calc
      _≤(L:ℚ)^(R+1)*ε:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) (by dsimp [ε];positivity)
      _=1/2:=by dsimp [ε];field_simp
  have h2:(R:ℚ)*W^(j+1)/L<1/2:=by
    have hq:(2:ℚ)*R*W^(R+1)<L:=by exact_mod_cast hsize
    have h3:(R:ℚ)*W^(j+1)≤(R:ℚ)*W^(R+1):=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hWq (by omega)) (by positivity)
    apply (div_lt_iff₀ hLq).mpr
    linarith
  linarith
#print axioms xing_narrow_explicit_precision
end Erdos287
