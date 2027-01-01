import XingTaggedUniformProduct
import XingTaggedScaleBudget
import XingGeneralTaggedPrimeBand
open scoped BigOperators
namespace Erdos287

theorem xing_tagged_dyadic_budget_general (j b K L R C:ℕ) (hprod:L*R≤2^C*K^2) (hK:K≤2^b):
    2*(L*R)*(10*2^(j/2)+1)+2≤2^(j/2+2*b+C+7) := by
  have hK2:K^2≤(2^b)^2:=Nat.pow_le_pow_left hK _
  have h2:(2^b:ℕ)^2=2^(2*b):=by rw [←pow_mul,mul_comm]
  rw [h2] at hK2
  have hLR:L*R≤2^C*2^(2*b):=hprod.trans (Nat.mul_le_mul_left _ hK2)
  have h1:0<(2:ℕ)^(j/2):=by positivity
  have h2':0<(2:ℕ)^(2*b):=by positivity
  have h3:0<(2:ℕ)^C:=by positivity
  calc
    _≤2*(2^C*2^(2*b))*(10*2^(j/2)+1)+2:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hLR)) _
    _≤128*(2^(j/2)*(2^(2*b)*2^C)):=by
      have hx:1≤(2:ℕ)^C*2^(2*b):=by
        have hh:0<(2:ℕ)^C*2^(2*b):=by positivity
        omega
      have hy:(2:ℕ)^C*2^(2*b)≤2^C*2^(2*b)*2^(j/2):=by simpa using Nat.mul_le_mul_left (2^C*2^(2*b)) (show 1≤(2:ℕ)^(j/2) by omega)
      have hz:1≤2^C*2^(2*b)*2^(j/2):=hx.trans hy
      nlinarith
    _=_:=by simp only [pow_add];norm_num;ring

#print axioms xing_tagged_dyadic_budget_general

set_option maxHeartbeats 500000

/-- Transfer the small tagged cofactor loss to the original
exponential prime-band supply. The extra binary width is only 2b,
where K≤2^b bounds the short-cofactor contacts. -/
theorem xing_tagged_aligned_supply_general (p₀ p₁ C:ℕ) (hp₀:p₀.Prime) (hp₁:p₁.Prime) (hne:p₀≠p₁) (ho₀:Odd p₀) (ho₁:Odd p₁) (hc:p₀*p₁≤2^C) : ∃ J:ℕ,∀ z Z r c j b X q A K:ℕ,
    J≤j→0<r→q.Prime→3≤q→0<A→¬p₀∣A→¬p₁∣A→0<K→K≤2^b→
    0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
    z<(r+1)*j→c+r+r*j+j/2+2*b+C+7≤z→
    ∃ L R:ℕ,∃ P S:Finset ℕ,
      K<L∧K<R∧(2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
      2^(j/2)*P.card.choose r≤S.card ∧
      (∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1))∧L∣A*n-1∧R∣A*n+1) ∧
      ∀ p:ℕ,p.Prime→p≠p₀→p≠p₁→p.Coprime L∧p.Coprime R := by
  obtain ⟨J,hJ⟩:=xing_tagged_prime_band_general p₀ p₁ hp₀ hp₁ hne ho₀ ho₁
  refine ⟨J,?_⟩
  intro z Z r c j b X q A K hj hr hq hq3 hA h3 h5 hK hKb hX hXZ hZlo hZhi hw hlo hhi
  obtain ⟨L,R,P,hl,ht,hlo',hto,hLR,hprod,hAl,hAt,hPcount,hP,hprime⟩:=hJ j hj q A K hK h3 h5
  have hL:Z<(2^j:ℕ)^r*2^j:=by
    rw [←pow_succ,←pow_mul]
    exact hZhi.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [mul_comm] using (show z+1≤(r+1)*j by omega)))
  have hwidth:2^c*((2^(j+1):ℕ)^r*(2*(L*R)*(10*2^(j/2)+1)+2))≤Z:=by
    calc
      _≤2^c*((2^(j+1):ℕ)^r*2^(j/2+2*b+C+7)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (xing_tagged_dyadic_budget_general j b K L R C (hprod.trans (Nat.mul_le_mul_right _ hc)) hKb))
      _=2^(c+r+r*j+j/2+2*b+C+7):=by rw [←pow_mul];simp only [←pow_add]; congr 1;ring
      _≤2^z:=Nat.pow_le_pow_right (by decide) hhi
      _≤Z:=hZlo
  have hwidth':(2^(j+1):ℕ)^r*(2*(L*R)*(10*2^(j/2)+1)+2)≤Z-X:=Nat.le_of_mul_le_mul_left (hwidth.trans hw) (by positivity : 0<(2:ℕ)^c)
  obtain ⟨S,hS,hprop⟩:=xing_tagged_uniform_product P r (2^j) (2^(j+1)) q X Z A L R (10*2^(j/2)) K (2^(j/2)) hq hq3 hA hX hXZ
    (Nat.pow_le_pow_right (by decide) (by omega)) hl ht hlo' hto hLR hAl hAt hP hL hwidth' (xing_tagged_dyadic_density j)
  exact ⟨L,R,P,S,hl,ht,hPcount,hS,hprop,hprime⟩

#print axioms xing_tagged_aligned_supply_general
end Erdos287
