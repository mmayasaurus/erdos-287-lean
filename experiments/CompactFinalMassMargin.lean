import CompactAdaptedBoundedSupply
import CompactDyadicAlign
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open AdaptedMenuFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem final_mass_margins (B Q:ℕ) (U:Finset ℕ)
    (hB:1000≤B) (h20:20∣B) (hQ:10000≤Q)
    (hU:U.card*Q≤3*B) (hUF:U⊆Finset.Icc ((B+4)/5) B):
    bandMass (mandatoryBand ((B+4)/5) B)+2*(U.card:ℚ)/((B+4)/5:ℕ)≤1 ∧
    1≤bandMass (Finset.Icc ((B+4)/5) B\U) := by
  let A:ℕ:=(B+4)/5
  obtain ⟨a,ha⟩:=h20
  have hAeq:A=4*a:=by dsimp [A];omega
  have hA:0<A:=by omega
  have hAq:(0:ℚ)<A:=by exact_mod_cast hA
  have hBq:(B:ℚ)=5*A:=by exact_mod_cast (show B=5*A by omega)
  have hU10000:U.card*10000≤3*B:=(Nat.mul_le_mul_left U.card hQ).trans hU
  have hUq:(U.card:ℚ)*10000≤3*B:=by exact_mod_cast hU10000
  constructor
  · change bandMass (mandatoryBand A B)+2*(U.card:ℚ)/A≤1
    have hh:bandMass (mandatoryBand A B)≤23/24+2/(A:ℚ):=by
      rw [hAeq,ha];push_cast;exact mandatory_quarter_mass a (by omega)
    have ha50:(200:ℚ)≤A:=by exact_mod_cast (show 200≤A by dsimp [A];omega)
    have hd:2/(A:ℚ)≤1/100:=by apply (div_le_iff₀ hAq).2;linarith
    have hd2:2*(U.card:ℚ)/A≤3/1000:=by apply (div_le_iff₀ hAq).2;linarith
    linarith
  · change 1≤bandMass (Finset.Icc A B\U)
    have hfull:=full_five_mass A hA
    rw [show 5*A=B by omega] at hfull
    have hmass:=bandMass_le_card U A hA (fun x hx=>(Finset.mem_Icc.mp (hUF hx)).1)
    have hmass':bandMass U≤3/2000:=hmass.trans (by apply (div_le_iff₀ hAq).2;linarith)
    have hs:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hUF
    change bandMass (Finset.Icc A B\U)+bandMass U=bandMass (Finset.Icc A B) at hs
    linarith

theorem final_error_bound (B N O E R:ℕ) (hB:1000≤B) (h20:20∣B)
    (hO:O*(10000*(N+1))≤B) (hE:E*(10000*(N+1))≤B) (hN:10000*(N+1)≤B):
    (1+(O:ℚ)+((E-R:ℕ):ℚ))/((B+4)/5:ℕ)≤1/((N:ℚ)+1) := by
  let A:ℕ:=(B+4)/5
  obtain ⟨a,ha⟩:=h20
  have hAq:(0:ℚ)<A:=by exact_mod_cast (show 0<A by dsimp [A];omega)
  have hBq:(B:ℚ)=5*A:=by exact_mod_cast (show B=5*A by dsimp [A];omega)
  have hoQ:(O:ℚ)*10000*((N:ℚ)+1)≤B:=by
    exact_mod_cast (show O*10000*(N+1)≤B by simpa [Nat.mul_assoc] using hO)
  have hEQ:(E:ℚ)*10000*((N:ℚ)+1)≤B:=by
    exact_mod_cast (show E*10000*(N+1)≤B by simpa [Nat.mul_assoc] using hE)
  have hER:((E-R:ℕ):ℚ)≤E:=by exact_mod_cast Nat.sub_le E R
  have hNq:(0:ℚ)<(N:ℚ)+1:=by positivity
  have hNQ:(10000:ℚ)*((N:ℚ)+1)≤B:=by exact_mod_cast hN
  change (1+(O:ℚ)+((E-R:ℕ):ℚ))/(A:ℚ)≤1/((N:ℚ)+1)
  rw [div_le_div_iff₀ hAq hNq]
  have hh:=mul_le_mul_of_nonneg_right hER hNq.le
  nlinarith only [hoQ,hEQ,hNQ,hBq,hh]

#print axioms final_mass_margins
#print axioms final_error_bound
end Erdos287.FreeLayerLift
