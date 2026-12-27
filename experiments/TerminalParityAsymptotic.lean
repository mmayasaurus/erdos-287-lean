import TerminalParityBand
open Filter
open scoped Topology BigOperators
open Classical
namespace Erdos287
/-- For any fixed cofactor width L, arbitrarily large dyadic bands
force at least L sqrt(H) omissions of either parity not accounted
for by the original high support. The width parameter can also
grow within the explicit conditions of terminal_parity_band. -/
theorem eventually_terminal_parity_band (L K:ℕ) (hL:0<L) (hK:0<K) :
    ∃ H₀:ℕ,∀ H≥H₀,∀ a≤3*L*H,∀ S:Finset ℕ,
     (∀ n∈S,0<n∧n≤8*L*H)→(gridMass S).den∣K→
     ∀ b<2,(L:ℝ)*(H:ℝ)^(1/2:ℝ) ≤
      (((Finset.Icc a (8*L*H)).filter (fun n=>n∉S∧¬highPoleSite (2*H) n∧n%2=b)).card:ℝ):=by
  obtain ⟨B,hB⟩:=eventually_atTop.mp eventually_halfPrimePool_large
  refine ⟨max B (2*max (16*L) (max K (poleBudget (16*L)))),?_⟩
  intro H hH a ha S hS hg b hb
  have hcount:=hB H ((le_max_left _ _).trans hH)
  have hsize:2*max (16*L) (max K (poleBudget (16*L)))≤H:=(le_max_right _ _).trans hH
  have h1:16*L≤H/2:=by
    have h:=le_max_left (16*L) (max K (poleBudget (16*L)))
    omega
  have h2:K≤H/2:=by
    have h:K≤max (16*L) (max K (poleBudget (16*L))):=(le_max_left _ _).trans (le_max_right _ _)
    omega
  have h3:poleBudget (16*L)≤H/2:=by
    have h:poleBudget (16*L)≤max (16*L) (max K (poleBudget (16*L))):=(le_max_right _ _).trans (le_max_right _ _)
    omega
  have hc:=terminal_parity_band S a H L K hL hK ha h1 h2 h3 hS hg b hb
  have hcast: ((halfPrimePool H).card:ℝ)*L≤
      (((Finset.Icc a (8*L*H)).filter (fun n=>n∉S∧¬highPoleSite (2*H) n∧n%2=b)).card:ℝ):=by exact_mod_cast hc
  calc
    _≤(L:ℝ)*((halfPrimePool H).card:ℝ):=mul_le_mul_of_nonneg_left hcount (by positivity)
    _≤_:=by simpa [mul_comm] using hcast
#print axioms eventually_terminal_parity_band
end Erdos287
