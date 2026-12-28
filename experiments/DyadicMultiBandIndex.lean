import ProtectedPrimeColumnSupply
open Filter
open scoped BigOperators
namespace Erdos287
/-- The dyadic columns between 2^(6 log₂ n) and 2^(7 log₂ n)
are disjoint, lie between n⁵ and n⁷ for large n, and their
number is at least a fixed multiple of log(2 n⁷). -/
def multibandIndices (n:ℕ):Finset ℕ :=
  (Finset.Icc (6*Nat.log 2 n) (7*Nat.log 2 n)).image (fun k=>2^k)
theorem multiband_indices_geometry (n:ℕ) (hn:64≤n) (p:ℕ):
    (∀ W∈multibandIndices n,n^5≤W∧W≤n^7∧2≤W) ∧
    (↑(multibandIndices n):Set ℕ).PairwiseDisjoint (protectedHalfColumns p) ∧
    (1/8:ℝ)*Real.log (2*(n:ℝ)^7)≤((multibandIndices n).card:ℝ) := by
  let l:=Nat.log 2 n
  have hn0:n≠0:=by omega
  have hl:6≤l:=Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hlow:2^l≤n:=Nat.pow_log_le_self 2 hn0
  have hhigh:n<2^(l+1):=Nat.lt_pow_succ_log_self (by decide) n
  have hbase:2≤n:=by omega
  have hgeom:∀ W∈multibandIndices n,∃ k,6*l≤k∧k≤7*l∧W=2^k:=by
    intro W hW
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hW
    exact ⟨k,(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro W hW
    obtain ⟨k,hk,hk',rfl⟩:=hgeom W hW
    have hlo:n^5≤2^(6*l):=by
      calc
        _≤(2^(l+1))^5:=Nat.pow_le_pow_left hhigh.le _
        _=2^((l+1)*5):=by rw [pow_mul]
        _≤_:=Nat.pow_le_pow_right (by decide) (by omega)
    have hhi:2^(7*l)≤n^7:=by
      rw [mul_comm 7 l,pow_mul]
      exact Nat.pow_le_pow_left hlow _
    exact ⟨hlo.trans (Nat.pow_le_pow_right (by decide) hk),(Nat.pow_le_pow_right (by decide) hk').trans hhi,(show 2≤n^5 by exact hbase.trans (by simpa using Nat.pow_le_pow_right (by omega:0<n) (show 1≤5 by decide))).trans (hlo.trans (Nat.pow_le_pow_right (by decide) hk))⟩
  · intro W hW Z hZ hne
    obtain ⟨k,hk,hk',rfl⟩:=hgeom W hW
    obtain ⟨j,hj,hj',rfl⟩:=hgeom Z hZ
    have hkl:1≤k:=by omega
    have hjl:1≤j:=by omega
    have hkW:2≤2^k:=by simpa using Nat.pow_le_pow_right (by decide:0<2) hkl
    have hjW:2≤2^j:=by simpa using Nat.pow_le_pow_right (by decide:0<2) hjl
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
  · have hinj:Function.Injective (fun k:ℕ=>(2^k:ℕ)):=by
      intro x y h
      have hx:=congrArg (Nat.log 2) h
      simpa [Nat.log_pow (by decide:1<2)] using hx
    have hc:(multibandIndices n).card=l+1:=by
      rw [multibandIndices,Finset.card_image_of_injective _ hinj,Nat.card_Icc]
      change 7*l+1-6*l=l+1
      omega
    rw [hc,Nat.cast_add,Nat.cast_one]
    have hln2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    have hln2p:0<Real.log 2:=Real.log_pos (by norm_num)
    have hln:Real.log (n:ℝ)≤((l:ℝ)+1)*Real.log 2:=by
      have h:=Real.log_le_log (by exact_mod_cast (show 0<n by omega)) (show (n:ℝ)≤(2:ℝ)^(l+1) by exact_mod_cast hhigh.le)
      rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
      exact h
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by exact_mod_cast hn0)),Real.log_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hln2 (show 0≤(l:ℝ)+1 by positivity)]
#print axioms multiband_indices_geometry
end Erdos287
