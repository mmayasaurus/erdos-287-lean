import XingDyadicRealPrimePool
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The smooth-product supply now follows at every integer dyadic target
scale satisfying an explicit separation, with no assumed prime pool.
The quantitative count retains the actual prime-pool cardinality. -/
theorem xing_dyadic_actual_supply :
    ∃ J:ℕ,∀ z r c X q:ℕ,0<r→q.Prime→3≤q→0<X→X≤2^z→
      2^z≤2^c*(2^z-X)→
      (4*r+3)*max J (4*(r+c+12))≤4*z→
      ∃ j:ℕ, J≤j ∧ 4*(r+c+12)≤j ∧ z<(r+1)*j ∧
        c+r+r*j+j/2+10≤z ∧
        ∃ P S:Finset ℕ,
          (2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
          2^(j/2)*P.card.choose r≤S.card ∧
          ∀ n∈S,0<n∧Odd n∧¬q∣n∧X≤n∧n≤2^z∧
            (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1)) := by
  classical
  obtain ⟨J,hJ⟩:=xing_dyadic_prime_pool
  refine ⟨J,?_⟩
  intro z r c X q hr hq hq3 hX hXZ hwidth hz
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
  have hgeo' := xing_root_band_geometry X (2^z) (2^j) (2*2^j) r (2^(j/2)) (2^c) (by positivity) hX hwidth hgeo.1 hgeo.2
  have hU:2*2^j=2^(j+1):=by rw [pow_succ']
  have hP':∀ p∈P,p.Prime∧Odd p∧p≠q∧2^j≤p∧p≤2*2^j:=by simpa [hU] using hP
  obtain ⟨S,hS,hprop⟩:=xing_uniform_product_supply P r (2^j) (2*2^j) q X (2^z) (2^(j/2)) hq hq3 hX hXZ (by omega) hP' hgeo'.1 hgeo'.2
  exact ⟨j,hjJ,hjr,hlo,hhi,P,S,hPcount,hS,by simpa [hU] using hprop⟩

#print axioms xing_dyadic_actual_supply
end Erdos287
