import AllowedHoleTransfer
import ConditionedConnectivity
open scoped BigOperators
namespace ConditionedHoles

/-- Bounded-step interpolation for true denominator sets respecting F. -/
theorem conditioned_bracket (F : Finset ℕ) (a b N h G : ℕ) (v : ℕ→ℕ)
    (hab : a≤b) (hv : StrictMono v)
    (hF : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F)
    (hV : ∀ i < N,allowed F a b (v i))
    (hstep : ∀ i,i+1 < N → v (i+1)≤v i+G)
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (T : ℚ) (hlo : (∑ n∈keep F a b v y,(1:ℚ)/n)≤T)
    (hhi : T≤∑ n∈keep F a b v x,(1:ℚ)/n) :
    ∃ S : Finset ℕ,gapSafe S a b ∧ Disjoint F S ∧ S.card=b-a+1-F.card-h ∧
      0≤T-(∑ n∈S,(1:ℚ)/n) ∧ T-(∑ n∈S,(1:ℚ)/n)≤(G:ℚ)/((a+1:ℕ):ℚ)^2 := by
  let C := (∑ n∈Finset.Icc a b,(1:ℚ)/n)-(∑ n∈F,(1:ℚ)/n)
  rw [(keep_mass_card F a b N h v hab hv hF hV y hy).2] at hlo
  rw [(keep_mass_card F a b N h v hab hv hF hV x hx).2] at hhi
  have hmin : ∀ i < N,a+1≤v i := fun i hi=>(hV i hi).1
  obtain ⟨z,hz,hlo,hhi⟩ := connected_mass_bracket v N h (a+1) G C T hv (by omega) hmin hstep x y hx hy hlo hhi
  obtain ⟨hgap,hdis⟩ := keep_valid F a b N h v hab hv hF hV z hz
  obtain ⟨hc,hm⟩ := keep_mass_card F a b N h v hab hv hF hV z hz
  refine ⟨keep F a b v z,hgap,hdis,hc,?_,?_⟩
  · rwa [hm]
  · rw [hm,pow_two]; exact hhi
#print axioms conditioned_bracket
end ConditionedHoles
