module
public import UniformCofactorRow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem uniform_row_patterns (xs : List Nat) (p t a n A : Nat) (patterns : List (List Nat))
    (hp : p.Prime) (hweight : ∀ c∈List.range' a n,c∣A)
    (cert : ∀ ks∈choices (List.range' a n), (ks.map (fun c=>A/c)).sum%p=0 → ks∈patterns)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,a*p^(t+1)≤d) (hhi : ∀ d∈xs,d<(a+n)*p^(t+1)) :
    quotientRow xs (p^(t+1))∈patterns := by
  let H := p^(t+1)
  have hH : 0<H := Nat.pow_pos hp.pos
  have hs := quotientRow_sublist xs H a n hH hg hlo hhi
  have hc := top_layer_congruence p t A xs hp.one_lt
    (by intro r hr h1 h2; rcases (Nat.dvd_prime hp).mp hr with h|h <;> omega)
    hpos he (by
      intro d hd hv
      apply hweight
      apply hs.subset
      exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩)
  have hm : ((quotientRow xs H).map (fun c=>A/c)).sum%p=0 := by
    apply Nat.mod_eq_zero_of_dvd
    simpa [quotientRow,Function.comp_def,H] using hc
  exact cert _ (mem_choices_of_sublist hs) hm

#print axioms uniform_row_patterns
end Erdos287
