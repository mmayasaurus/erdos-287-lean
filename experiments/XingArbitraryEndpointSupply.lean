import XingDyadicActualSupply
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The dyadic construction works in arbitrary target intervals, since the
upper end lies between consecutive powers of two and the scale alignment
leaves a strict margin for the cofactor ceiling. -/
theorem xing_arbitrary_endpoint_supply :
    ∃ J:ℕ,∀ z Z r c X q:ℕ,0<r→q.Prime→3≤q→0<X→X≤Z→
      2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      (4*r+3)*max J (4*(r+c+12))≤4*z→
      ∃ j:ℕ, J≤j ∧ 4*(r+c+12)≤j ∧ z<(r+1)*j ∧
        c+r+r*j+j/2+10≤z ∧
        ∃ P S:Finset ℕ,
          (2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
          2^(j/2)*P.card.choose r≤S.card ∧
          ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤Z∧
            (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1)) := by
  classical
  obtain ⟨J,hJ⟩:=xing_dyadic_prime_pool
  refine ⟨J,?_⟩
  intro z Z r c X q hr hq hq3 hX hXZ hZlo hZhi hwidth hz
  let j:=4*z/(4*r+3)
  have hf:0<4*r+3:=by omega
  have hj:max J (4*(r+c+12))≤j:=(Nat.le_div_iff_mul_le hf).mpr (by simpa [mul_comm] using hz)
  have hjJ:J≤j:=(le_max_left _ _).trans hj
  have hjr:4*(r+c+12)≤j:=(le_max_right _ _).trans hj
  have he:=Nat.mod_add_div (4*z) (4*r+3)
  have hm:=Nat.mod_lt (4*z) hf
  change (4*z)%(4*r+3)+(4*r+3)*j=4*z at he
  have heq:(4*r+3)*j=4*(r*j)+3*j:=by ring
  rw [heq] at he
  have hlo:z<(r+1)*j:=by rw [show (r+1)*j=r*j+j by ring];omega
  have hhi:c+r+r*j+j/2+10≤z:=by omega
  obtain ⟨P,hPcount,hP⟩:=hJ j hjJ q
  have hgeo:=xing_dyadic_supply_scales z r j c (by omega) hlo hhi
  have hlo':Z<(2^j:ℕ)^r*2^j:=by
    rw [←pow_succ,←pow_mul]
    exact hZhi.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [mul_comm] using (show z+1≤(r+1)*j by omega)))
  have hhi':2^c*((2*2^j)^r*(2*(2^(j/2)+(2^j:ℕ).sqrt+2)*60+4))≤Z:=hgeo.2.trans hZlo
  have hgeo' := xing_root_band_geometry X Z (2^j) (2*2^j) r (2^(j/2)) (2^c) (by positivity) hX hwidth hlo' hhi'
  have hU:2*2^j=2^(j+1):=by rw [pow_succ']
  have hP':∀ p∈P,p.Prime∧Odd p∧p≠q∧2^j≤p∧p≤2*2^j:=by simpa [hU] using hP
  obtain ⟨S,hS,hprop⟩:=xing_uniform_product_supply P r (2^j) (2*2^j) q X Z (2^(j/2)) hq hq3 hX hXZ (by omega) hP' hgeo'.1 hgeo'.2
  exact ⟨j,hjJ,hjr,hlo,hhi,P,S,hPcount,hS,by simpa [hU] using hprop⟩

#print axioms xing_arbitrary_endpoint_supply
end Erdos287
