import ActualConditionedBracket
import ForcedHoleCongruence
open scoped BigOperators
namespace ConditionedHoles
/-- If F consists only of p and 2p for primes above 7, any interior
residue-55 site modulo 210 is an allowed optional hole. -/
theorem residue_allowed (F : Finset ℕ) (a b n : ℕ)
    (hF : ∀ d∈F,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (hn : n%210=55) (ha : a < n) (hb : n < b) :
    allowed F a b n := by
  refine ⟨ha,hb,?_,?_,?_⟩
  · intro h
    obtain ⟨p,hp,h7,he|he⟩ := hF n h
    · exact (forced_hole_safe_residue n p hn hp h7).2.2.1 he
    · exact (forced_hole_safe_residue n p hn hp h7).2.2.2.1 he
  · intro h
    obtain ⟨p,hp,h7,he|he⟩ := hF (n-1) h
    · exact (forced_hole_safe_residue n p hn hp h7).1 he
    · exact (forced_hole_safe_residue n p hn hp h7).2.1 he
  · intro h
    obtain ⟨p,hp,h7,he|he⟩ := hF (n+1) h
    · exact (forced_hole_safe_residue n p hn hp h7).2.2.2.2.1 he
    · exact (forced_hole_safe_residue n p hn hp h7).2.2.2.2.2 he
#print axioms residue_allowed

/-- Every two consecutive allowed sites are at most 210 apart,
provided the ordered sequence lists every allowed interior site. -/
theorem allowed_gap_210 (F : Finset ℕ) (a b N : ℕ) (v : ℕ→ℕ)
    (hv : StrictMono v) (hV : ∀ i < N,allowed F a b (v i))
    (hcover : ∀ n,allowed F a b n → ∃ i < N,v i=n)
    (hF : ∀ d∈F,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p)) :
    ∀ i,i+1 < N → v (i+1)≤v i+210 := by
  intro i hi
  by_contra h
  obtain ⟨n,hn1,hn2,hn3⟩ := safe_residue_in_every_210 (v i+1)
  have hnI : v i < n ∧ n < v (i+1) := by omega
  have hna : a < n := (hV i (by omega)).1.trans hnI.1
  have hnb : n < b := hnI.2.trans (hV (i+1) hi).2.1
  obtain ⟨j,hj,hje⟩ := hcover n (residue_allowed F a b n hF hn3 hna hnb)
  have hj1 : i < j := by
    by_contra hn
    have hh := hv.monotone (by omega : j ≤ i)
    omega
  have hj2 : j < i+1 := by
    by_contra hn
    have hh := hv.monotone (by omega : i+1 ≤ j)
    omega
  omega
#print axioms allowed_gap_210

theorem prime_conditioned_bracket (F : Finset ℕ) (a b N h : ℕ) (v : ℕ→ℕ)
    (hab : a≤b) (hv : StrictMono v)
    (hF : ∀ n∈F,a < n ∧ n < b ∧ n+1∉F)
    (hV : ∀ i < N,allowed F a b (v i))
    (hcover : ∀ n,allowed F a b n → ∃ i < N,v i=n)
    (hFp : ∀ d∈F,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (x y : Fin h→ℕ) (hx : feasible v N h x) (hy : feasible v N h y)
    (T : ℚ) (hlo : (∑ n∈keep F a b v y,(1:ℚ)/n)≤T)
    (hhi : T≤∑ n∈keep F a b v x,(1:ℚ)/n) :
    ∃ S : Finset ℕ,gapSafe S a b ∧ Disjoint F S ∧ S.card=b-a+1-F.card-h ∧
      0≤T-(∑ n∈S,(1:ℚ)/n) ∧ T-(∑ n∈S,(1:ℚ)/n)≤(210:ℚ)/((a+1:ℕ):ℚ)^2 := by
  exact conditioned_bracket F a b N h 210 v hab hv hF hV
    (allowed_gap_210 F a b N v hv hV hcover hFp) x y hx hy T hlo hhi
#print axioms prime_conditioned_bracket
end ConditionedHoles
