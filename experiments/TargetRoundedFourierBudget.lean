import FourierCubicBudget
import TargetUnitFourierTransfer
open scoped BigOperators
namespace Erdos287
/-- The integer cutoffs chosen by rounding satisfy the cubic support estimate
    whenever the corresponding divisor bound holds. -/
theorem target_rounded_fourier_budget (p : ℕ) [NeZero p]
    (J : Finset ℕ) (w : ℕ → ZMod p) (H R : ℕ) (E : ℝ)
    (hJ : ∀ j∈J, 0<j ∧ j≤H ∧ (j:ZMod p)*w j=1)
    (r:ZMod p) (hzero : ∀ S⊆J,(∑ j∈S,w j)≠r)
    (hsize : 2*(p:ℝ)<(2:ℝ)^J.card)
    (hdecay : Real.exp (-2*E)≤1/(2*(p:ℝ)))
    (hE : 0≤E) (hH : H≤p)
    (hdiv : ∀ t:ZMod p,t≠0→∀ s:ℤ,
      |s|≤(Nat.ceil ((H:ℝ)*(Nat.ceil ((p:ℝ)*Real.sqrt (2*E/J.card)):ℝ)/p)+1:ℕ)→
      (J.filter (fun j:ℕ=>(j:ℤ)∣(t.val:ℕ)+(s*p:ℤ))).card≤R) :
    (J.card:ℝ)≤28*R ∨ (J.card:ℝ)^3≤128*(R:ℝ)^2*(H:ℝ)^2*E := by
  have hp : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hN : (0:ℝ)<J.card := by
    by_contra! hn
    have hc : J.card=0 := by exact_mod_cast (le_antisymm hn (by positivity))
    rw [hc,pow_zero] at hsize
    have hp1 : (1:ℝ)≤p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    linarith
  let x := Real.sqrt (2*E/J.card)
  let U := Nat.ceil ((p:ℝ)*x)
  let B := Nat.ceil ((H:ℝ)*(U:ℝ)/p)+1
  have hx : 0≤x := Real.sqrt_nonneg _
  have hx2 : x^2=2*E/J.card := Real.sq_sqrt (by positivity)
  have hU0 : (p:ℝ)*x≤U := Nat.le_ceil _
  have hU1 : (U:ℝ)≤(p:ℝ)*x+1 := (Nat.ceil_lt_add_one (by positivity : 0≤(p:ℝ)*x)).le
  have hU : 2*E*(p:ℝ)^2≤(U:ℝ)^2*J.card := by
    have hsq := (sq_le_sq₀ (show 0≤(p:ℝ)*x by positivity) (show 0≤(U:ℝ) by positivity)).mpr hU0
    rw [mul_pow,hx2] at hsq
    have hh := (div_le_iff₀ hN).mp (show (p:ℝ)^2*(2*E)/J.card≤(U:ℝ)^2 by
      calc
        _ = (p:ℝ)^2*(2*E/J.card) := by ring
        _ ≤ _ := hsq)
    nlinarith
  have hB0 : (H:ℝ)*(U:ℝ)/p≤(Nat.ceil ((H:ℝ)*(U:ℝ)/p):ℝ) := Nat.le_ceil _
  have hB : H*U+p≤B*p := by
    have hh := (div_le_iff₀ hp).mp hB0
    have hb : (B:ℝ)=(Nat.ceil ((H:ℝ)*(U:ℝ)/p):ℝ)+1 := by simp [B]
    exact_mod_cast (show (H:ℝ)*U+p≤(B:ℝ)*p by rw [hb]; nlinarith)
  have hB1 : (B:ℝ)≤(H:ℝ)*(U:ℝ)/p+2 := by
    have hh := Nat.ceil_lt_add_one (show 0≤(H:ℝ)*(U:ℝ)/p by positivity)
    dsimp [B]
    push_cast
    linarith
  have hB2 : (B:ℝ)≤(H:ℝ)*x+3 := by
    have hh := mul_le_mul_of_nonneg_left hU1 (show 0≤(H:ℝ) by positivity)
    have hh' := (div_le_iff₀ hp).mpr (show (H:ℝ)*U≤((H:ℝ)*x+1)*p by
      have hhH : (H:ℝ)≤p := by exact_mod_cast hH
      nlinarith)
    linarith
  have hn := target_unit_fourier_divisor_transfer p J w H U B R E hJ r hzero hsize hdecay hE hU hB hdiv
  have hn' : (J.card:ℝ)≤2*(2*(B:ℝ)+1)*R := by exact_mod_cast hn
  apply cubic_support_budget (J.card:ℝ) R H E hN (by positivity) (by positivity) hE
  have hmul := mul_le_mul_of_nonneg_left hB2 (show 0≤4*(R:ℝ) by positivity)
  change (J.card:ℝ)≤14*R+4*R*H*x
  nlinarith
#print axioms target_rounded_fourier_budget
end Erdos287
