import XingTaggedUniformProduct
import XingTaggedScaleBudget
import XingTaggedPrimeBand
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Transfer the small tagged cofactor loss to the original
exponential prime-band supply. The extra binary width is only 2b,
where K≤2^b bounds the short-cofactor contacts. -/
theorem xing_tagged_aligned_supply : ∃ J:ℕ,∀ z Z r c j b X q A K:ℕ,
    J≤j→0<r→q.Prime→3≤q→0<A→¬3∣A→¬5∣A→0<K→K≤2^b→
    0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
    z<(r+1)*j→c+r+r*j+j/2+2*b+10≤z→
    ∃ L R:ℕ,∃ P S:Finset ℕ,
      K<L∧K<R∧(2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
      2^(j/2)*P.card.choose r≤S.card ∧
      (∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1))∧L∣A*n-1∧R∣A*n+1) ∧
      ∀ p:ℕ,p.Prime→p≠3→p≠5→p.Coprime L∧p.Coprime R := by
  obtain ⟨J,hJ⟩:=xing_tagged_prime_band
  refine ⟨J,?_⟩
  intro z Z r c j b X q A K hj hr hq hq3 hA h3 h5 hK hKb hX hXZ hZlo hZhi hw hlo hhi
  obtain ⟨L,R,P,hl,ht,hlo',hto,hLR,hprod,hAl,hAt,hPcount,hP,hprime⟩:=hJ j hj q A K hK h3 h5
  have hL:Z<(2^j:ℕ)^r*2^j:=by
    rw [←pow_succ,←pow_mul]
    exact hZhi.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [mul_comm] using (show z+1≤(r+1)*j by omega)))
  have hwidth:2^c*((2^(j+1):ℕ)^r*(2*(L*R)*(10*2^(j/2)+1)+2))≤Z:=by
    calc
      _≤2^c*((2^(j+1):ℕ)^r*2^(j/2+2*b+10)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (xing_tagged_dyadic_budget j b K L R hKb hprod))
      _=2^(c+r+r*j+j/2+2*b+10):=by rw [←pow_mul];simp only [←pow_add]; congr 1;ring
      _≤2^z:=Nat.pow_le_pow_right (by decide) hhi
      _≤Z:=hZlo
  have hwidth':(2^(j+1):ℕ)^r*(2*(L*R)*(10*2^(j/2)+1)+2)≤Z-X:=Nat.le_of_mul_le_mul_left (hwidth.trans hw) (by positivity : 0<(2:ℕ)^c)
  obtain ⟨S,hS,hprop⟩:=xing_tagged_uniform_product P r (2^j) (2^(j+1)) q X Z A L R (10*2^(j/2)) K (2^(j/2)) hq hq3 hA hX hXZ
    (Nat.pow_le_pow_right (by decide) (by omega)) hl ht hlo' hto hLR hAl hAt hP hL hwidth' (xing_tagged_dyadic_density j)
  exact ⟨L,R,P,S,hl,ht,hPcount,hS,hprop,hprime⟩

#print axioms xing_tagged_aligned_supply
end Erdos287
