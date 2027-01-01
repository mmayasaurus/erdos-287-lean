import CompactParityLogEdge
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- If the good starts have a positive linear density, the
arithmetic constraints force a reciprocal-width penalty of at
least the density divided by the block spacing. -/
theorem two_scale_quantitative_edge (S U B C:Finset ℕ) (a M h:ℕ)
    (hh:0<h) (hM:100≤M) (ha:0<a) (haM:a<M)
    (hU:∀ n∈U,a≤n ∧ 2*M<3*n ∧ n+3*h+2≤M)
    (hbig:∀ n∈U,n∉B→∃ p:ℕ,p.Prime∧n<p∧p≤n+h)
    (hhalf:∀ n∈U,(n+h)/2∉C→∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hdense:M≤20*(U.card-B.card-2*C.card))
    (hsum:gridMass S=1) :
    ((M+1:ℕ):ℝ)/((a+1:ℕ):ℝ) ≤ Real.exp (2-1/(100*(h:ℝ))) := by
  have hlog : Real.log ((M+1:ℕ):ℝ)-Real.log ((a+1:ℕ):ℝ) +
       ((U.card-B.card-2*C.card:ℕ):ℝ)/((3*h+2)*M:ℕ) ≤ 2 := by
    by_contra! hbad
    exact (two_scale_prime_log_obstruction S U B C a M h hh hM ha haM hU hbig hhalf hS hg hbad) hsum
  let k := U.card-B.card-2*C.card
  have hk : (M:ℝ)≤20*(k:ℝ) := by exact_mod_cast hdense
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hMR : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hb : (3*(h:ℝ)+2) ≤ 5*(h:ℝ) := by
    have hh1 : (1:ℝ)≤h := by exact_mod_cast hh
    linarith
  have hfrac : (1:ℝ)/(100*(h:ℝ))≤(k:ℝ)/((3*(h:ℝ)+2)*(M:ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h1 := mul_le_mul_of_nonneg_right hb hMR.le
    have h2 := mul_le_mul_of_nonneg_left hk (show 0≤5*(h:ℝ) by positivity)
    nlinarith
  push_cast at hlog
  have hlog' : Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1) ≤ 2-1/(100*(h:ℝ)) := by
    change Real.log ((M:ℝ)+1)-Real.log ((a:ℝ)+1)+(k:ℝ)/((3*(h:ℝ)+2)*(M:ℝ))≤2 at hlog
    linarith
  push_cast
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rwa [Real.log_div (by positivity) (by positivity)]

/-- A power-scale bound on the block size gives a corresponding
power-scale improvement over the classical logarithmic boundary.
The density and prime-supply hypotheses are retained. -/
theorem two_scale_power_edge (S U B C:Finset ℕ) (a M h:ℕ) (theta:ℝ)
    (hh:0<h) (hM:100≤M) (ha:0<a) (haM:a<M)
    (hU:∀ n∈U,a≤n ∧ 2*M<3*n ∧ n+3*h+2≤M)
    (hbig:∀ n∈U,n∉B→∃ p:ℕ,p.Prime∧n<p∧p≤n+h)
    (hhalf:∀ n∈U,(n+h)/2∉C→∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hdense:M≤20*(U.card-B.card-2*C.card))
    (hmh:(h:ℝ)≤(M:ℝ)^theta)
    (hsum:gridMass S=1) :
    ((M+1:ℕ):ℝ)/((a+1:ℕ):ℝ) ≤ Real.exp (2-1/(100*(M:ℝ)^theta)) := by
  apply (two_scale_quantitative_edge S U B C a M h hh hM ha haM hU hbig hhalf hS hg hdense hsum).trans
  apply Real.exp_le_exp.mpr
  have hpos : (0:ℝ)<100*(h:ℝ) := by positivity
  have hle : 100*(h:ℝ)≤100*(M:ℝ)^theta := mul_le_mul_of_nonneg_left hmh (by norm_num)
  have hrec := one_div_le_one_div_of_le hpos hle
  linarith

#print axioms two_scale_quantitative_edge
#print axioms two_scale_power_edge
end Erdos287.CompactPole

namespace Erdos287.CompactPole
/-- Concrete trimmed band and exception budget for the two-scale
edge theorem. This reduces the geometric and density hypotheses
to two short-interval prime-supply calls. -/
theorem trimmed_prime_band_edge (S B C:Finset ℕ) (a M h:ℕ) (theta:ℝ)
    (hh:0<h) (hM:1000≤M) (ha:0<a) (haM:2*a≤M)
    (hsmall:60*h≤M)
    (hbudget:25*(B.card+2*C.card)≤M)
    (hbig:∀ n∈Finset.Ico (7*M/10) (8*M/10),n∉B→
      ∃ p:ℕ,p.Prime∧n<p∧p≤n+h)
    (hhalf:∀ n∈Finset.Ico (7*M/10) (8*M/10),(n+h)/2∉C→
      ∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hmh:(h:ℝ)≤(M:ℝ)^theta)
    (hsum:gridMass S=1) :
    ((M+1:ℕ):ℝ)/((a+1:ℕ):ℝ) ≤ Real.exp (2-1/(100*(M:ℝ)^theta)) := by
  let U := Finset.Ico (7*M/10) (8*M/10)
  apply two_scale_power_edge S U B C a M h theta hh (by omega) ha (by omega) _ hbig hhalf hS hg _ hmh hsum
  · intro n hn
    have h := Finset.mem_Ico.mp hn
    exact ⟨by omega,by omega,by omega⟩
  · dsimp [U]
    rw [Nat.card_Ico]
    omega

#print axioms trimmed_prime_band_edge
end Erdos287.CompactPole
