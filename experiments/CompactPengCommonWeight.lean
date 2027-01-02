import CompactPengSingleFinsupp
import CompactPengCappedArithmeticExpansion
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1500000
theorem compact_zero_coeff_small (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d:Fin (n+2)→ℕ) (hd:d∈(compactZeroFinsupp n u h δ N W hh hcap hN he).support):
    ∀ i,(d i:ℝ)<N:=by
  intro i
  by_contra! hbad
  have hz:=compact_joint_coefficient_supported n u h δ N hh hcap hN he d i hbad
  exact (compact_zero_finsupp_shape n u h δ N W hh hcap hN he d hd).2.2.2.1 hz

/-- Restricting the coefficient on a prime event does not change the
actual weight: no supported nontrivial divisor is as large as the prime. -/
theorem compact_single_weight_eq_on_prime (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (a:Fin (n+2)→ℕ) (i:Fin (n+2)) (r:ℕ) (hprime:(a i*r+1).Prime)
    (hsize:N≤(a i*r+1:ℕ)):
    compactSieveSquare a (compactSingleFinsupp n u h δ N W hh hcap hN he i) r=
      compactSieveSquare a (compactZeroFinsupp n u h δ N W hh hcap hN he) r:=by
  classical
  let z:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
  have hf:lam=z.filter (fun d=>d i=1):=rfl
  unfold compactSieveSquare
  change (∑ d∈lam.support,if ∀ j,d j∣a j*r+1 then lam d else 0)^2=
    (∑ d∈z.support,if ∀ j,d j∣a j*r+1 then z d else 0)^2
  congr 1
  rw [hf,Finsupp.support_filter]
  calc
    _=∑ d∈z.support.filter (fun d=>d i=1),if ∀ j,d j∣a j*r+1 then z d else 0:=by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finsupp.filter_apply,if_pos (Finset.mem_filter.mp hd).2]
    _=_:=by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnd
      have hnot:d i≠1:=fun h=>hnd (Finset.mem_filter.mpr ⟨hd,h⟩)
      have hbad:¬∀ j,d j∣a j*r+1:=by
        intro hdiv
        have hp: d i=1∨d i=a i*r+1:=(Nat.dvd_prime hprime).mp (hdiv i)
        rcases hp with hone | heq
        · exact hnot hone
        · have ht:=compact_zero_coeff_small n u h δ N W hh hcap hN he d hd i
          rw [heq] at ht
          exact (not_lt_of_ge hsize) ht
      simp [hbad]
#print axioms compact_single_weight_eq_on_prime
end
end Erdos287.CompactPole
