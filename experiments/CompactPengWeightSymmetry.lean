import CompactPengCoordinateSymmetry
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1500000
theorem compact_zero_coeff_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ) (d:Fin (n+2)→ℕ):
    compactZeroCoeff n u h δ N W (compactReindex e ℕ d)=compactZeroCoeff n u h δ N W d:=by
  unfold compactZeroCoeff
  have hp:(∀ j,0<compactReindex e ℕ d j)↔∀ j,0<d j:=by
    constructor
    · intro h j; obtain ⟨i,rfl⟩:=e.surjective j;exact h i
    · intro h j;exact h (e j)
  have hc:(∀ j,(compactReindex e ℕ d j).Coprime W)↔∀ j,(d j).Coprime W:=by
    constructor
    · intro h j;obtain ⟨i,rfl⟩:=e.surjective j;exact h i
    · intro h j;exact h (e j)
  simp only [hp,hc,compact_coefficient_reindex]
theorem compact_sieve_weight_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (a:Fin (n+2)→ℕ) (r:ℕ):
    compactSieveSquare (compactReindex e ℕ a) (compactZeroFinsupp n u h δ N W hh hcap hN he) r=
    compactSieveSquare a (compactZeroFinsupp n u h δ N W hh hcap hN he) r:=by
  classical
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  have hcoeff(d:Fin (n+2)→ℕ):lam (compactReindex e ℕ d)=lam d:=compact_zero_coeff_reindex n e u h δ N W d
  have hsup(d:Fin (n+2)→ℕ):compactReindex e ℕ d∈lam.support↔d∈lam.support:=by
    rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,hcoeff]
  unfold compactSieveSquare
  change (∑ d∈lam.support,if ∀ j,d j∣compactReindex e ℕ a j*r+1 then lam d else 0)^2=_
  congr 1
  apply Finset.sum_bij (fun d _=>(compactReindex e ℕ).symm d)
  · intro d hd
    exact (hsup ((compactReindex e ℕ).symm d)).mp (by simpa using hd)
  · intro d _ f _ H
    exact (compactReindex e ℕ).symm.injective H
  · intro d hd
    exact ⟨compactReindex e ℕ d,(hsup d).mpr hd,by simp⟩
  · intro d hd
    have hdiv:(∀ j,d j∣compactReindex e ℕ a j*r+1)↔∀ j,(compactReindex e ℕ).symm d j∣a j*r+1:=by
      constructor
      · intro H j
        simpa using H (e.symm j)
      · intro H j
        simpa using H (e j)
    have hval:=hcoeff ((compactReindex e ℕ).symm d)
    rw [Equiv.apply_symm_apply] at hval
    change (if _ then lam d else 0)=(if _ then lam ((compactReindex e ℕ).symm d) else 0)
    simp only [hdiv,hval]
#print axioms compact_zero_coeff_reindex
#print axioms compact_sieve_weight_reindex
end
end Erdos287.CompactPole
