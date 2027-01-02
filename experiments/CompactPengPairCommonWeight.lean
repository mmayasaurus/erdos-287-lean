import CompactPengCommonWeight
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1500000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The small-joint capped physical coefficients agree exactly with the
original coefficients on two simultaneous prime events. -/
theorem compact_pair_coeff_eq_on_marks (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W y:ℕ)
    (ha:0<a) (hs:∀ t≤0,u t=1) (d:Fin (n+2)→ℕ)
    (h0:d (compactJointOrder n (.inl 0))=1)
    (h1:d (compactJointOrder n (.inl 1))=1):
    compactCappedCoeff (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) d=
      compactZeroCoeff n u h δ N W d:=by
  let i:=compactJointOrder n (.inl 0)
  let j:=compactJointOrder n (.inl 1)
  have hP:∀ p:ℕ,p.Prime→p∣d j→p≤y:=by
    intro p hp hdiv
    rw [h1] at hdiv
    exact False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))
  unfold compactCappedCoeff compactZeroCoeff
  by_cases H:(∀ i,0<d i)∧(∀ i,(d i).Coprime W)
  · rw [if_pos H,if_pos ⟨H.1,H.2,hP⟩]
    unfold compactMarkedRealCoefficient compactJointRealCoefficient
    rw [if_pos h0,h1]
    simp only [ArithmeticFunction.moebius_apply_one,Int.cast_one,Nat.cast_one,Real.log_one,zero_div,one_mul]
    rw [compact_small_profile_one u a 0 ha (by simp) ha.le hs,one_mul]
    apply Finset.sum_congr rfl
    intro f hf
    apply Finset.prod_congr rfl
    intro l hl
    split_ifs with H'
    · rcases H' with eq|eq
      · rw [eq,h0];simp
      · rw [eq,h1];simp
    · rfl
  · rw [if_neg H,if_neg (fun H'=>H ⟨H'.1,H'.2.1⟩)]

theorem compact_pair_weight_eq_on_primes (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W y:ℕ)
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (A:Fin (n+2)→ℕ) (r:ℕ)
    (hp:(A (compactJointOrder n (.inl 0))*r+1).Prime)
    (hq:(A (compactJointOrder n (.inl 1))*r+1).Prime)
    (hpN:N≤(A (compactJointOrder n (.inl 0))*r+1:ℕ))
    (hqN:N≤(A (compactJointOrder n (.inl 1))*r+1:ℕ)):
    compactSieveSquare A (compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he) r=
      compactSieveSquare A (compactZeroFinsupp n u h δ N W hh hcap hN he) r:=by
  classical
  let i:=compactJointOrder n (.inl 0)
  let j:=compactJointOrder n (.inl 1)
  let z:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  have hsmall(d:Fin (n+2)→ℕ)(hd:d∈lam.support)(l:Fin (n+2)):(d l:ℝ)<N:=by
    by_contra! H
    have hz:=Finsupp.mem_support_iff.mp hd
    change compactCappedCoeff (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) d≠0 at hz
    unfold compactCappedCoeff at hz
    split_ifs at hz
    · exact hz (compact_marked_real_supported (compactJointOrder n) u a h N (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he d l H)
    · exact hz rfl
  have hpins(d:Fin (n+2)→ℕ)(hd:∀ l,d l∣A l*r+1)(hdi:(d i:ℝ)<N)(hdj:(d j:ℝ)<N):
      d i=1∧d j=1:=by
    constructor
    · rcases (Nat.dvd_prime hp).mp (hd i) with H|H
      · exact H
      · rw [H] at hdi
        exact False.elim (not_lt_of_ge hpN hdi)
    · rcases (Nat.dvd_prime hq).mp (hd j) with H|H
      · exact H
      · rw [H] at hdj
        exact False.elim (not_lt_of_ge hqN hdj)
  unfold compactSieveSquare
  change (∑ d∈lam.support,if ∀ l,d l∣A l*r+1 then lam d else 0)^2=
    (∑ d∈z.support,if ∀ l,d l∣A l*r+1 then z d else 0)^2
  congr 1
  have hsum(F:(Fin (n+2)→ℕ)→₀ℝ)(hd:∀ d∈F.support,∀ l,(d l:ℝ)<N):
      (∑ d∈F.support,if ∀ l,d l∣A l*r+1 then F d else 0)=
      ∑ d∈(F.support.filter (fun d=>d i=1∧d j=1)),if ∀ l,d l∣A l*r+1 then F d else 0:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hdF hnot
    have H:¬∀ l,d l∣A l*r+1:=by
      intro H
      exact hnot (Finset.mem_filter.mpr ⟨hdF,hpins d H (hd d hdF i) (hd d hdF j)⟩)
    simp [H]
  rw [hsum lam hsmall,hsum z (compact_zero_coeff_small n u h δ N W hh hcap hN he)]
  have hcoeff(d:Fin (n+2)→ℕ)(H:d i=1∧d j=1):lam d=z d:=by
    change compactCappedCoeff _ _ _ _ _ _ _ _ d=compactZeroCoeff _ _ _ _ _ _ d
    exact compact_pair_coeff_eq_on_marks n u a h δ N W y ha hs d H.1 H.2
  have hset:lam.support.filter (fun d=>d i=1∧d j=1)=z.support.filter (fun d=>d i=1∧d j=1):=by
    ext d
    simp only [Finset.mem_filter,Finsupp.mem_support_iff]
    constructor
    · intro H
      exact ⟨by rw [←hcoeff d H.2];exact H.1,H.2⟩
    · intro H
      exact ⟨by rw [hcoeff d H.2];exact H.1,H.2⟩
  rw [hset]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hcoeff d (Finset.mem_filter.mp hd).2]

#print axioms compact_pair_coeff_eq_on_marks
#print axioms compact_pair_weight_eq_on_primes
end
end Erdos287.CompactPole
