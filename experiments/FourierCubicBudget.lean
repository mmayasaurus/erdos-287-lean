import UnitFourierDivisorTransfer
namespace Erdos287
/-- A rounded linear-plus-square-root support bound implies a cubic bound. -/
theorem cubic_support_budget (N R H E : ℝ)
    (hN:0<N) (hR:0≤R) (hH:0≤H) (hE:0≤E)
    (h : N≤14*R+4*R*H*Real.sqrt (2*E/N)) :
    N≤28*R ∨ N^3≤128*R^2*H^2*E := by
  by_cases hn : N≤28*R
  · exact Or.inl hn
  · right
    have hs : N/2≤4*R*H*Real.sqrt (2*E/N) := by linarith
    have hs2 := (sq_le_sq₀ (show 0≤N/2 by positivity)
      (show 0≤4*R*H*Real.sqrt (2*E/N) by positivity)).mpr hs
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤2*E/N)] at hs2
    have hh := (le_div_iff₀ hN).mp (show (N/2)^2≤((4*R*H)^2*(2*E))/N by
      calc
        _ ≤ (4*R*H)^2*(2*E/N) := hs2
        _ = _ := by ring)
    nlinarith
#print axioms cubic_support_budget
end Erdos287
