import XingDyadicRealPrimePool
import XingSmallTagPowers
namespace Erdos287

/-- For fixed tags based on 3 and 5 the existing dyadic prime pool
needs no additional removals once the band starts above 5. -/
theorem xing_tagged_prime_band : ∃ J:ℕ,∀ j≥J,∀ q A K:ℕ,
    0<K→¬3∣A→¬5∣A→
    ∃ L R:ℕ,∃ P:Finset ℕ,K<L∧K<R∧Odd L∧Odd R∧L.Coprime R∧
      L*R≤15*K^2∧A.Coprime L∧A.Coprime R∧
      (2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
      (∀ p∈P,p.Prime∧Odd p∧p≠q∧2^j≤p∧p≤2^(j+1)∧p.Coprime L∧p.Coprime R) ∧
      ∀ p:ℕ,p.Prime→p≠3→p≠5→p.Coprime L∧p.Coprime R := by
  obtain ⟨J,hJ⟩:=xing_dyadic_prime_pool
  refine ⟨max J 3,?_⟩
  intro j hj q A K hK h3 h5
  obtain ⟨L,R,hl,hr,hlo,hro,hLR,hprod,hcop,hprime⟩:=xing_tag_pair_bounds 3 5 K (by decide) (by decide) (by decide) (by decide) (by decide) hK
  obtain ⟨P,hP,hprop⟩:=hJ j ((le_max_left _ _).trans hj) q
  obtain ⟨hAl,hAr⟩:=hcop A h3 h5
  refine ⟨L,R,P,hl,hr,hlo,hro,hLR,by norm_num at hprod;exact hprod,hAl,hAr,hP,?_,hprime⟩
  intro p hp
  obtain ⟨hpr,hpo,hne,hpL,hpU⟩:=hprop p hp
  have hbig:8≤p:=(Nat.pow_le_pow_right (by decide : 0<2) ((le_max_right _ _).trans hj)).trans hpL
  obtain ⟨hcL,hcR⟩:=hprime p hpr (by omega) (by omega)
  exact ⟨hpr,hpo,hne,hpL,hpU,hcL,hcR⟩

#print axioms xing_tagged_prime_band
end Erdos287
