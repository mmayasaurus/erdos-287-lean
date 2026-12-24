module
public import UniformCofactorRow
public import Compact449TwoMarks
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
/-- The same 449 certificate applies to every prime-power scale. -/
theorem scale449_two_marks (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,449^(t+1)≤d) (hhi : ∀ d∈xs,d<37*449^(t+1))
    (h28 : 449^(t+1)*28∈xs) (h32 : 449^(t+1)*32∈xs) :
    ((quotientRow xs (449^(t+1))).map (fun c=>144403552893600/c)).sum≤582529177250999 := by
  have hp : Nat.Prime 449 := by decide
  have hH : 0<449^(t+1) := Nat.pow_pos (by decide)
  have hs := quotientRow_sublist xs (449^(t+1)) 1 36 hH hg (by simpa using hlo) hhi
  have hc := top_layer_congruence 449 t 144403552893600 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      apply (show ∀ c∈List.range' 1 36,c∣144403552893600 by decide +kernel)
      apply hs.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs (449^(t+1))).map (fun c=>144403552893600/c)).sum%449=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def] using hc
  exact compact449_two_marks _ (by change (quotientRow xs (449^(t+1))).Sublist (List.range' 1 36); exact hs)
    ((quotientRow_mem xs _ 28 hH).mpr h28)
    ((quotientRow_mem xs _ 32 hH).mpr h32) hm
#print axioms scale449_two_marks
end Erdos287
