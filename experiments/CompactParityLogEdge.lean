import CompactParityTwoScale
import HarmonicMassBracket
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A logarithmic version of the two-scale obstruction. The
exception counts remain explicit, allowing any short-interval
prime supply theorem to be used without changing this transfer. -/
theorem two_scale_prime_log_obstruction (S U B C:Finset ℕ) (a M h:ℕ)
    (hh:0<h) (hM:100≤M) (ha:0<a) (haM:a<M)
    (hU:∀ n∈U,a≤n ∧ 2*M<3*n ∧ n+3*h+2≤M)
    (hbig:∀ n∈U,n∉B→∃ p:ℕ,p.Prime∧n<p∧p≤n+h)
    (hhalf:∀ n∈U,(n+h)/2∉C→∃ q:ℕ,q.Prime∧(n+h)/2<q∧q≤(n+h)/2+h)
    (hS:∀ d∈S,0<d∧d≤M) (hg:compactGapSafe S a M)
    (hlog:2<Real.log ((M+1:ℕ):ℝ)-Real.log ((a+1:ℕ):ℝ) +
       ((U.card-B.card-2*C.card:ℕ):ℝ)/((3*h+2)*M:ℕ)):
    gridMass S ≠ 1 := by
  apply two_scale_prime_mass_obstruction S U B C a M h hh hM ha hU hbig hhalf hS hg
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  have he : (∑ i∈Finset.Ico a M,(1:ℝ)/(i+1)) = ∑ n∈Finset.Icc (a+1) M,(n:ℝ)⁻¹ := by
    simp only [one_div]
    have hs:=Finset.sum_Ico_add' (fun n:ℕ=>(n:ℝ)⁻¹) a M (c:=1)
    rw [show Finset.Ico (a+1) (M+1)=Finset.Icc (a+1) M by ext n; simp] at hs
    push_cast at hs
    exact hs
  rw [he]
  push_cast at hlog
  have H := Erdos287.full_interval_log_lower (a+1) M (by omega) (by omega)
  push_cast at H
  linarith

#print axioms two_scale_prime_log_obstruction
end Erdos287.CompactPole
