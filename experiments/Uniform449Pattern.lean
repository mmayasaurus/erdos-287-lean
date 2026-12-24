module
public import UniformCofactorRow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem row449_pattern_certificate :
    ∀ ks∈choices (List.range' 2 9),
      (ks.map (fun c=>2520/c)).sum%449=0 → ks=[] ∨ ks=[6,7,8,10] := by
  decide +kernel

theorem uniform449_pattern (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,2*449^(t+1)≤d) (hhi : ∀ d∈xs,d<11*449^(t+1)) :
    quotientRow xs (449^(t+1))=[] ∨ quotientRow xs (449^(t+1))=[6,7,8,10] := by
  let H := 449^(t+1)
  have hp : Nat.Prime 449 := by decide
  have hH : 0<H := Nat.pow_pos (by decide)
  have hs := quotientRow_sublist xs H 2 9 hH hg hlo hhi
  have hc := top_layer_congruence 449 t 2520 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      apply (show ∀ c∈List.range' 2 9,c∣2520 by decide +kernel)
      apply hs.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs H).map (fun c=>2520/c)).sum%449=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def,H] using hc
  exact row449_pattern_certificate _ (mem_choices_of_sublist hs) hm

/-- Explicit omission at all prime-power scales under the row hypotheses. -/
theorem uniform449_absent (xs : List Nat) (t c : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,2*449^(t+1)≤d) (hhi : ∀ d∈xs,d<11*449^(t+1))
    (hc : c∉[6,7,8,10]) : 449^(t+1)*c∉xs := by
  intro hm
  have hh := (quotientRow_mem xs _ c (Nat.pow_pos (by decide))).mpr hm
  rcases uniform449_pattern xs t hg hpos he hlo hhi with h|h
  · rw [h] at hh; simp at hh
  · rw [h] at hh; exact hc hh

theorem uniform449_equivalent (xs : List Nat) (t c d : Nat)
    (hg : smallGaps xs) (hpos : ∀ n∈xs,0<n) (he : numer xs=denom xs)
    (hlo : ∀ n∈xs,2*449^(t+1)≤n) (hhi : ∀ n∈xs,n<11*449^(t+1))
    (hc : c∈[6,7,8,10]) (hd : d∈[6,7,8,10]) :
    449^(t+1)*c∈xs ↔ 449^(t+1)*d∈xs := by
  have hH : 0<449^(t+1) := Nat.pow_pos (by decide)
  rw [←quotientRow_mem xs _ c hH,←quotientRow_mem xs _ d hH]
  rcases uniform449_pattern xs t hg hpos he hlo hhi with h|h
  · simp [h]
  · simp [h,hc,hd]
#print axioms uniform449_pattern
#print axioms uniform449_absent
#print axioms uniform449_equivalent
end Erdos287
