import XingFixedAvoidProduct
import XingDyadicRealPrimePool
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The dyadic prime band automatically avoids a fixed prime product
at large scales, and the cofactor budget has only a fixed multiplier. -/
theorem xing_fixed_avoid_aligned_supply (D B:ℕ) (hD:0<D) (hDB:D≤2^B):
    ∃ J:ℕ,∀ z Z r c j X:ℕ,J≤j→0<r→0<X→X≤Z→2^z≤Z→Z<2^(z+1)→Z≤2^c*(Z-X)→
      z<(r+1)*j→c+r+r*j+j/2+B+5≤z→
      ∃ P S:Finset ℕ,(2:ℝ)^j/4≤((P.card+2:ℕ):ℝ)*Real.log (2^(j+1):ℕ) ∧
       2^(j/2)*P.card.choose r≤S.card ∧
       ∀ n∈S,0<n∧Odd n∧n.Coprime D∧X≤n∧n≤Z∧
        (∀ p:ℕ,p.Prime→p∣n→n.factorization p≤1∧p≤2^(j+1)) := by
  obtain ⟨J,hJ⟩:=xing_dyadic_prime_pool
  refine ⟨max J (D+1),?_⟩
  intro z Z r c j X hj hr hX hXZ hZlo hZhi hw hlo hhi
  obtain ⟨P,hPcount,hP⟩:=hJ j ((le_max_left _ _).trans hj) 2
  have hP':∀ p∈P,p.Prime∧Odd p∧2^j≤p∧p≤2^(j+1)∧p.Coprime D:=by
    intro p hp
    obtain ⟨hpr,hpo,_,hpL,hpU⟩:=hP p hp
    refine ⟨hpr,hpo,hpL,hpU,hpr.coprime_iff_not_dvd.mpr ?_⟩
    intro hpd
    have h1:p≤D:=Nat.le_of_dvd hD hpd
    have h2:D+1≤j:=(le_max_right _ _).trans hj
    have h3:=Nat.lt_two_pow_self (n:=j)
    omega
  have hL:Z<(2^j:ℕ)^r*2^j:=by
    rw [←pow_succ,←pow_mul]
    exact hZhi.trans_le (Nat.pow_le_pow_right (by decide) (by simpa [mul_comm] using (show z+1≤(r+1)*j by omega)))
  have hwidth:2*D*(5*2^(j/2)+1)+2≤2^(j/2+B+5):=by
    have h1:0<(2:ℕ)^(j/2):=by positivity
    have h2:0<(2:ℕ)^B:=by positivity
    calc
      _≤2*2^B*(5*2^(j/2)+1)+2:=Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDB)) _
      _≤32*(2^(j/2)*2^B):=by nlinarith
      _=_:=by rw [pow_add,pow_add];norm_num;ring
  have hwidth':(2^(j+1):ℕ)^r*(2*D*(5*2^(j/2)+1)+2)≤Z-X:=by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2:ℕ)^c)
    calc
      _≤2^c*((2^(j+1):ℕ)^r*2^(j/2+B+5)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwidth)
      _=2^(c+r+r*j+j/2+B+5):=by rw [←pow_mul];simp only [←pow_add];congr 1;ring
      _≤2^z:=Nat.pow_le_pow_right (by decide) hhi
      _≤Z:=hZlo
      _≤_:=hw
  have hcount:((2^(j/2):ℕ):ℝ)+((2^j:ℕ).sqrt:ℝ)≤(3:ℝ)*(5*2^(j/2):ℕ)/4:=by
    have hs:(2^j:ℕ).sqrt≤2^(j/2+1):=by
      apply le_of_lt
      apply Nat.sqrt_lt'.mpr
      have he:j<2*(j/2+1):=by omega
      have hh:(2:ℕ)^j<2^(2*(j/2+1)):=Nat.pow_lt_pow_right (by decide) he
      rw [Nat.mul_comm 2,pow_mul] at hh
      exact hh
    have hsR:((2^j:ℕ).sqrt:ℝ)≤((2^(j/2+1):ℕ):ℝ):=by exact_mod_cast hs
    push_cast at hsR ⊢
    rw [pow_succ] at hsR
    linarith [show (0:ℝ)≤(2:ℝ)^(j/2) by positivity]
  obtain ⟨S,hS,hprop⟩:=xing_fixed_avoid_product P r (2^j) (2^(j+1)) X Z D (5*2^(j/2)) (2^(j/2)) hD hX hXZ
    (Nat.pow_le_pow_right (by decide) (by omega)) hP' hL hwidth' hcount
  exact ⟨P,S,hPcount,hS,hprop⟩

#print axioms xing_fixed_avoid_aligned_supply
end Erdos287
