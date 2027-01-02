import CompactPengPairReference
import CompactPengPairCommonWeight
import CompactPengOrdinaryWeightMoment
import CompactPengJointSharedCount
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Log-weight conversion for the actual marked source. Only the lower
log bound is needed to upper-bound its ordinary prime mass. -/
theorem compact_pair_source_upper (n D:ℕ) (N X I S Z:ℝ)
    (hN:1<N) (hZ:0<Z) (hX:0≤X) (hI:0≤I)
    (hlog:Real.log N*S≤(X*I/Z)*(1+2/1000000:ℝ)):
    S≤(1+1/100000:ℝ)*(X*I/(Z*Real.log N)):=by
  have hL:=Real.log_pos hN
  have hS:=mul_le_mul_of_nonneg_left (by norm_num:(1+2/1000000:ℝ)≤1+1/100000) (div_nonneg (mul_nonneg hX hI) hZ.le)
  have h':S≤((X*I/Z)*(1+1/100000:ℝ))/Real.log N:=by
    apply (le_div_iff₀ hL).mpr
    linarith only [hlog,hS]
  convert h' using 1 <;> ring

/-- The finite sum that counts both prime events under the original
weight. This definition does not assume an independence of the events. -/
def compactOrdinaryPairCount {k:ℕ} (A:Fin k→ℕ) (W L R:ℕ)
    (i j:Fin k) (lam:(Fin k→ℕ)→₀ℝ):ℝ :=
  ∑ r∈Finset.Ioc L R,if W∣r∧(A i*r+1).Prime∧(A j*r+1).Prime
    then compactSieveSquare A lam r else 0

def compactPairSourceWeight {k:ℕ} (A:Fin k→ℕ) (W:ℕ)
    (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ) (r:ℕ):ℝ :=
  if W∣r∧(A i*r+1).Prime then compactSieveSquare A lam r else 0

theorem compact_pair_source_nonneg {k:ℕ} (A:Fin k→ℕ) (W:ℕ)
    (i:Fin k) (lam:(Fin k→ℕ)→₀ℝ) (r:ℕ):
    0≤compactPairSourceWeight A W i lam r:=by
  unfold compactPairSourceWeight
  split_ifs <;> simp [compactSieveSquare,sq_nonneg]

/-- Any nonnegative sieve majorant for the second form bounds the joint
prime count, exactly as in Peng's two-stage decomposition. -/
theorem compact_pair_majorization (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W y L R:ℕ)
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (A:Fin (n+2)→ℕ) (hA:∀ i,0<A i) (hNL:N≤L)
    (g:ℕ→ℝ) (hg:∀ m,0≤g m) (hmajor:∀ m:ℕ,m.Prime→N≤(m:ℝ)→1≤g m):
    let i:=compactJointOrder n (.inl 0)
    let j:=compactJointOrder n (.inl 1)
    let z:=compactZeroFinsupp n u h δ N W hh hcap hN he
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    compactOrdinaryPairCount A W L R i j z≤
      ∑ r∈Finset.Ioc L R,compactPairSourceWeight A W i lam r*g (A j*r+1):=by
  classical
  dsimp only
  unfold compactOrdinaryPairCount
  apply Finset.sum_le_sum
  intro r hr
  split_ifs with H
  · have hn:N≤r:=hNL.trans (by exact_mod_cast (Finset.mem_Ioc.mp hr).1.le)
    have hsize(l:Fin (n+2)):N≤(A l*r+1:ℕ):=by
      refine hn.trans ?_
      have hA':1≤A l:=hA l
      exact_mod_cast (show r≤A l*r+1 by have hh:=Nat.mul_le_mul_right r hA';simp at hh;omega)
    rw [←compact_pair_weight_eq_on_primes n u a h δ N W y ha ha' hh hcap hN hs he A r H.2.1 H.2.2 (hsize _) (hsize _)]
    unfold compactPairSourceWeight
    rw [if_pos ⟨H.1,H.2.1⟩]
    exact le_mul_of_one_le_right (sq_nonneg _) (hmajor _ H.2.2 (hsize _))
  · exact mul_nonneg (compact_pair_source_nonneg _ _ _ _ _) (hg _)
#print axioms compact_pair_source_upper
#print axioms compact_pair_majorization
end
end Erdos287.CompactPole
