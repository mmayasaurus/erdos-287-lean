import CompactPengLaplaceBridge
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000
/-- A retained coordinate contributes the exact physical Gram integral,
while the two unretained coordinates are evaluated at the origin.
This is the one-coordinate bridge needed for the reduced joint model. -/
theorem compact_physical_pair {a b : ℝ→ℂ} {f g:ℝ→ℂ}
    (ha:Integrable (fun s=>a s*compactFrequency s))
    (hb:Integrable (fun s=>b s*compactFrequency s))
    (hf:∀ t>0,f t=∫ s,a s*compactFrequency s*compactMellinExponential t s)
    (hg:∀ t>0,g t=∫ s,b s*compactFrequency s*compactMellinExponential t s) :
    (∫ z:ℝ×ℝ,a z.1*b z.2*(compactFrequency z.1*compactFrequency z.2/(compactFrequency z.1+compactFrequency z.2))) =
    ∫ t in Ioi (0:ℝ),f t*g t := by
  have he:=compact_rational_laplace_identity ha hb
  calc
    _ = ∫ z:ℝ×ℝ, (a z.1*compactFrequency z.1)*(b z.2*compactFrequency z.2)/(compactFrequency z.1+compactFrequency z.2) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by ring
    _ = ∫ t in Ioi (0:ℝ), (∫ s,a s*compactFrequency s*compactMellinExponential t s)*(∫ s,b s*compactFrequency s*compactMellinExponential t s):=he
    _ = _:=by apply setIntegral_congr_fun measurableSet_Ioi; intro t ht; dsimp only; rw [←hf t ht,←hg t ht]

/-- A marked coordinate's integral instead evaluates its primitive at zero. -/
theorem compact_vacant_pair {a b P Q:ℝ→ℂ}
    (hP:P 0=∫ s,a s*compactMellinExponential 0 s)
    (hQ:Q 0=∫ s,b s*compactMellinExponential 0 s) :
    (∫ z:ℝ×ℝ,a z.1*b z.2)=P 0*Q 0 :=by
  change (∫ z:ℝ×ℝ,a z.1*b z.2 ∂(volume.prod volume))=P 0*Q 0
  rw [integral_prod_mul]
  simpa [compactMellinExponential] using congrArg₂ (·*·) hP.symm hQ.symm
#print axioms compact_physical_pair
#print axioms compact_vacant_pair
end
end Erdos287.CompactPole
