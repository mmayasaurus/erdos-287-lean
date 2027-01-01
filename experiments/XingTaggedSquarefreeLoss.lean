import XingTaggedNeighborProtection
import SelbergOddSquarefree
open scoped BigOperators
namespace Erdos287

/-- Squarefree loss in an odd tagged progression. Primes dividing the
stride cannot divide the starting residue, so their square divisors
cost nothing; the other square divisors retain the classical 1/4 bound. -/
theorem xing_tag_squarefree_loss (H u D M:ℕ) (hD:0<D) (hu:Odd u)
    (hu0:0<u) (hc:u.Coprime D) (hM:∀ i<H,u+2*D*i≤M):
    (((Finset.range H).filter (fun i=>¬Squarefree (u+2*D*i))).card:ℝ)≤(H:ℝ)/4+M.sqrt:=by
  classical
  let B:Finset ℕ:=(Finset.range H).filter (fun i=>¬Squarefree (u+2*D*i))
  let F:ℕ→Finset ℕ:=fun k=>(Finset.range H).filter (fun i=>(2*(k+1)+1)^2∣u+2*D*i)
  have hsub:B⊆(Finset.range M.sqrt).biUnion F:=by
    intro i hi
    obtain ⟨hi,hs⟩:=Finset.mem_filter.mp hi
    obtain ⟨k,hk,hdiv⟩:=odd_square_divisor_index (u+2*D*i) M (by omega) (hM i (Finset.mem_range.mp hi))
      (by obtain ⟨v,hv⟩:=hu;exact ⟨v+D*i,by rw [hv];ring⟩) hs
    exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_filter.mpr ⟨hi,hdiv⟩⟩
  have hh:B.card≤∑ k∈Finset.range M.sqrt,(F k).card:=(Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hreal:(B.card:ℝ)≤∑ k∈Finset.range M.sqrt,((F k).card:ℝ):=by exact_mod_cast hh
  have hlocal:∀ k:ℕ,((F k).card:ℝ)≤(H:ℝ)/((2*(k+1)+1:ℕ):ℝ)^2+1:=by
    intro k
    let m:= (2*(k+1)+1)^2
    have hm:0<m:=by positivity
    by_cases hcop:Nat.Coprime (2*D) m
    · have hr:=sieve_coprime_progression_error H m (2*D) u hm (by omega) hcop
      have hq:(((Finset.range H).filter (fun i=>m∣u+2*D*i)).card:ℚ)≤(H:ℚ)/m+1:=by linarith [(abs_lt.mp hr).2]
      have hcast:(((((Finset.range H).filter (fun i=>m∣u+2*D*i)).card:ℚ):ℝ))≤(((H:ℚ)/m+1:ℚ):ℝ):=(Rat.cast_le).mpr hq
      simpa [F,m,Rat.cast_add,Rat.cast_div,Rat.cast_one] using hcast
    · have h2:Nat.Coprime 2 m:=by
        apply Nat.Coprime.pow_right
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have he:¬D.Coprime m:=fun hd=>hcop (h2.mul_left hd)
      have hg:1<Nat.gcd D m:=by
        have h0:0<Nat.gcd D m:=Nat.gcd_pos_of_pos_left _ hD
        change Nat.gcd D m≠1 at he
        omega
      have hF:F k=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hd:m∣u+2*D*i:=(Finset.mem_filter.mp hi).2
        have hgd:Nat.gcd D m∣u+2*D*i:=(Nat.gcd_dvd_right _ _).trans hd
        have hgd':Nat.gcd D m∣2*D*i:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) i
        have hgu:Nat.gcd D m∣u:=(Nat.dvd_add_iff_left hgd').mpr (by simpa [Nat.add_comm] using hgd)
        have h1:Nat.gcd D m∣1:=by rw [←hc];exact Nat.dvd_gcd hgu (Nat.gcd_dvd_left _ _)
        have hle:=Nat.le_of_dvd (by decide : 0<1) h1
        omega
      rw [hF,Finset.card_empty]
      positivity
  calc
    _≤∑ k∈Finset.range M.sqrt,((F k).card:ℝ):=hreal
    _≤∑ k∈Finset.range M.sqrt,((H:ℝ)/((2*(k+1)+1:ℕ):ℝ)^2+1):=Finset.sum_le_sum (fun k _=>hlocal k)
    _≤_:=by
      simp_rw [div_eq_mul_inv,←one_div]
      rw [Finset.sum_add_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      have hs:=odd_square_reciprocal_budget M.sqrt
      have hle:∑ k∈Finset.range M.sqrt,(1:ℝ)/((2*(k+1)+1:ℕ):ℝ)^2≤1/4:=by
        linarith [show (0:ℝ)≤1/(4*(M.sqrt+1:ℕ):ℝ) by positivity]
      nlinarith [mul_le_mul_of_nonneg_left hle (show (0:ℝ)≤H by positivity)]

#print axioms xing_tag_squarefree_loss
end Erdos287
