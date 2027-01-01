import XingDyadicRealPrimePool
import XingSmallTagPowers
namespace Erdos287

/-- For fixed tags based on 3 and 5 the existing dyadic prime pool
needs no additional removals once the band starts above 5. -/
theorem xing_tagged_prime_band_general (p₀ p₁:ℕ) (hp₀:p₀.Prime) (hp₁:p₁.Prime) (hne:p₀≠p₁) (ho₀:Odd p₀) (ho₁:Odd p₁) : ∃ J:ℕ,∀ j≥J,∀ q A K:ℕ,
    0<K→¬p₀∣A→¬p₁∣A→
    ∃ L R:ℕ,∃ P:Finset ℕ,K<L∧K<R∧Odd L∧Odd R∧L.Coprime R∧
      L*R≤p₀*p₁*K^2∧A.Coprime L∧A.Coprime R∧
      (2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
      (∀ p∈P,p.Prime∧Odd p∧p≠q∧2^j≤p∧p≤2^(j+1)∧p.Coprime L∧p.Coprime R) ∧
      ∀ p:ℕ,p.Prime→p≠p₀→p≠p₁→p.Coprime L∧p.Coprime R := by
  obtain ⟨J,hJ⟩:=xing_dyadic_prime_pool
  refine ⟨max J (max p₀ p₁+1),?_⟩
  intro j hj q A K hK h3 h5
  obtain ⟨L,R,hl,hr,hlo,hro,hLR,hprod,hcop,hprime⟩:=xing_tag_pair_bounds p₀ p₁ K hp₀ hp₁ hne ho₀ ho₁ hK
  obtain ⟨P,hP,hprop⟩:=hJ j ((le_max_left _ _).trans hj) q
  obtain ⟨hAl,hAr⟩:=hcop A h3 h5
  refine ⟨L,R,P,hl,hr,hlo,hro,hLR,hprod,hAl,hAr,hP,?_,hprime⟩
  intro p hp
  obtain ⟨hpr,hpo,hne,hpL,hpU⟩:=hprop p hp
  have hbig:max p₀ p₁<p:=by
    have hj':max p₀ p₁+1≤j:=(le_max_right _ _).trans hj
    have h:=Nat.lt_two_pow_self (n:=j)
    omega
  obtain ⟨hcL,hcR⟩:=hprime p hpr (by have :=le_max_left p₀ p₁;omega) (by have :=le_max_right p₀ p₁;omega)
  exact ⟨hpr,hpo,hne,hpL,hpU,hcL,hcR⟩

#print axioms xing_tagged_prime_band_general
end Erdos287
