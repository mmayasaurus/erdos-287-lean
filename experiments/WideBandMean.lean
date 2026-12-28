import PrimeAvoidanceVariance
import PrimeDyadicReciprocalMass
import ProtectedPrimeColumnSupply
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- Use a fixed number of successive doubling bands in the
*exponent*. Each contributes a uniform positive reciprocal mass.
The resulting union can have as large a mean as desired. -/
def wideBandIndices (n t:ℕ):Finset ℕ:=
  (Finset.Icc (6*Nat.log 2 n) (t*Nat.log 2 n)).image (fun e=>2^e)
def wideBandPrimes (n t p:ℕ):Finset ℕ:=(wideBandIndices n t).biUnion (protectedHalfColumns p)
theorem wide_band_geometry (n t p:ℕ) (hn:64≤n):
    (∀ W∈wideBandIndices n t,n^5≤W∧W≤n^t∧2≤W) ∧
    (↑(wideBandIndices n t):Set ℕ).PairwiseDisjoint (protectedHalfColumns p) ∧
    (∀ q∈wideBandPrimes n t p,q.Prime∧q≠p∧q≤2*n^t) := by
  let l:=Nat.log 2 n
  have hn0:n≠0:=by omega
  have hl:6≤l:=Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hlow:2^l≤n:=Nat.pow_log_le_self 2 hn0
  have hhigh:n<2^(l+1):=Nat.lt_pow_succ_log_self (by decide) n
  have hgeom:∀ W∈wideBandIndices n t,∃ k,6*l≤k∧k≤t*l∧W=2^k:=by
    intro W hW
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hW
    exact ⟨k,(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2,rfl⟩
  have hg:∀ W∈wideBandIndices n t,n^5≤W∧W≤n^t∧2≤W:=by
    intro W hW
    obtain ⟨k,hk,hk',rfl⟩:=hgeom W hW
    have hlo:n^5≤2^(6*l):=by
      calc
        _≤(2^(l+1))^5:=Nat.pow_le_pow_left hhigh.le _
        _=2^((l+1)*5):=by rw [pow_mul]
        _≤_:=Nat.pow_le_pow_right (by decide) (by omega)
    have hhi:2^(t*l)≤n^t:=by rw [mul_comm t l,pow_mul];exact Nat.pow_le_pow_left hlow _
    exact ⟨hlo.trans (Nat.pow_le_pow_right (by decide) hk),(Nat.pow_le_pow_right (by decide) hk').trans hhi,(show 2≤n^5 by exact (show 2≤n by omega).trans (by simpa using Nat.pow_le_pow_right (by omega:0<n) (show 1≤5 by decide))).trans (hlo.trans (Nat.pow_le_pow_right (by decide) hk))⟩
  refine ⟨hg,?_,?_⟩
  · intro W hW Z hZ hne
    obtain ⟨k,hk,hk',rfl⟩:=hgeom W hW
    obtain ⟨j,hj,hj',rfl⟩:=hgeom Z hZ
    have hkW:2≤2^k:=(hg _ hW).2.2
    have hjW:2≤2^j:=(hg _ hZ).2.2
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨_,_,_,hlo,hhi⟩:=protected_half_columns_geometry p (2^k) hkW q hq
    obtain ⟨_,_,_,hlo',hhi'⟩:=protected_half_columns_geometry p (2^j) hjW q hq'
    have hkj:k≠j:=fun h=>hne (by rw [h])
    rcases lt_or_gt_of_ne hkj with h|h
    · have hpow:2*2^k≤2^j:=by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hpow:2*2^j≤2^k:=by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · intro q hq
    obtain ⟨W,hW,hqW⟩:=Finset.mem_biUnion.mp hq
    obtain ⟨hpr,_,hne,_,hhi⟩:=protected_half_columns_geometry p W (hg W hW).2.2 q hqW
    exact ⟨hpr,hne,hhi.trans (Nat.mul_le_mul_left 2 (hg W hW).2.1)⟩
#print axioms wide_band_geometry

theorem protected_column_reciprocal_lower (p W:ℕ) (hW:2≤W)
    (hc:(W:ℝ)/(5*Real.log (2*(W:ℝ)))≤((protectedHalfColumns p W).card:ℝ)):
    1/(10*Real.log (2*(W:ℝ)))≤primeReciprocalMean (protectedHalfColumns p W) := by
  have hW0:0<(W:ℝ):=by exact_mod_cast (show 0<W by omega)
  have hlog:0<Real.log (2*(W:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*W by omega))
  have h:=mul_le_mul_of_nonneg_right hc (show 0≤1/(2*(W:ℝ)) by positivity)
  unfold primeReciprocalMean
  have he:(W:ℝ)/(5*Real.log (2*(W:ℝ)))*(1/(2*(W:ℝ)))=1/(10*Real.log (2*(W:ℝ))):=by field_simp <;> norm_num
  rw [he] at h
  refine h.trans ?_
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply Finset.sum_le_sum
  intro q hq
  have hq':=protected_half_columns_geometry p W hW q hq
  exact one_div_le_one_div_of_le (by exact_mod_cast hq'.1.pos) (by exact_mod_cast hq'.2.2.2.2)
#print axioms protected_column_reciprocal_lower
end Erdos287
