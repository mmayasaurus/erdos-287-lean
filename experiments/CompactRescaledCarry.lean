import CompactCarryResidualDepth
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def scaledRaw (p k N:ℕ) : List (ℕ×ℕ)→ℕ
 | [] => N
 | (r,u)::U => scaledRaw p (k+1) (r*N+p^k*u) U

def scaledFailure (p C:ℕ) : List (ℕ×ℕ)→Option ℕ
 | [] => none
 | (r,u)::U => if p∣r*C+u then (scaledFailure p ((r*C+u)/p) U).map Nat.succ else some 0

theorem scaled_raw_mul (p a k N:ℕ) (U:List (ℕ×ℕ)) :
    scaledRaw p (k+a) (p^a*N) U=p^a*scaledRaw p k N U := by
  induction U generalizing k N with
  | nil => rfl
  | cons x U ih =>
    rcases x with ⟨r,u⟩
    simp only [scaledRaw]
    have he:r*(p^a*N)+p^(k+a)*u=p^a*(r*N+p^k*u):=by rw [pow_add];ring
    rw [he,show k+a+1=k+1+a by omega,ih]

theorem scaled_raw_unit (p k N:ℕ) (U:List (ℕ×ℕ)) (hp:p.Prime)
    (hk:0<k) (hN:¬p∣N) (hr:∀ x∈U,¬p∣x.1):
    ¬p∣scaledRaw p k N U := by
  induction U generalizing k N with
  | nil => exact hN
  | cons x U ih =>
    rcases x with ⟨r,u⟩
    simp only [scaledRaw]
    apply ih _ _ (by omega) _ (fun x hx=>hr x (by simp [hx]))
    intro h
    have hh:p∣p^k*u:=dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hprod: p∣r*N:=(Nat.dvd_add_iff_left hh).mpr h
    rcases hp.dvd_mul.mp hprod with h | h
    · exact hr (r,u) (by simp) h
    · exact hN h

theorem scaled_failure_exact (p C:ℕ) (U:List (ℕ×ℕ)) (f:ℕ) (hp:p.Prime)
    (hr:∀ x∈U,¬p∣x.1) (h:scaledFailure p C U=some f):
    f<U.length ∧ p^f∣scaledRaw p 0 C U ∧ ¬p^(f+1)∣scaledRaw p 0 C U := by
  induction U generalizing C f with
  | nil => simp [scaledFailure] at h
  | cons x U ih =>
    rcases x with ⟨r,u⟩
    by_cases hd:p∣r*C+u
    · rw [scaledFailure,if_pos hd] at h
      cases hh:scaledFailure p ((r*C+u)/p) U with
      | none => simp [hh] at h
      | some j =>
        simp [hh] at h
        subst f
        obtain ⟨hj,hv,hn⟩:=ih _ j (fun x hx=>hr x (by simp [hx])) hh
        have he:scaledRaw p 0 C ((r,u)::U)=p*scaledRaw p 0 ((r*C+u)/p) U:=by
          simp only [scaledRaw,pow_zero,one_mul,zero_add]
          conv_lhs => rw [←Nat.mul_div_cancel' hd]
          simpa using scaled_raw_mul p 1 0 ((r*C+u)/p) U
        refine ⟨by simp;omega,?_,?_⟩
        · rw [he,pow_succ']; exact Nat.mul_dvd_mul_left p hv
        · rw [he,pow_succ'];intro h;exact hn (Nat.dvd_of_mul_dvd_mul_left hp.pos h)
    · simp [scaledFailure,hd] at h
      subst f
      refine ⟨by simp,by simp,?_⟩
      simp only [scaledRaw,pow_zero,one_mul,zero_add,pow_one]
      exact scaled_raw_unit p 1 (r*C+u) U hp (by decide) hd (fun x hx=>hr x (by simp [hx]))

theorem scaled_success_exact (p C:ℕ) (U:List (ℕ×ℕ)) (hp:p.Prime)
    (h:scaledFailure p C U=none):
    p^U.length∣scaledRaw p 0 C U := by
  induction U generalizing C with
  | nil => simp [scaledRaw]
  | cons x U ih =>
    rcases x with ⟨r,u⟩
    by_cases hd:p∣r*C+u
    · rw [scaledFailure,if_pos hd] at h
      have hn:scaledFailure p ((r*C+u)/p) U=none:=by
        cases hh:scaledFailure p ((r*C+u)/p) U <;> simp_all
      have he:scaledRaw p 0 C ((r,u)::U)=p*scaledRaw p 0 ((r*C+u)/p) U:=by
        simp only [scaledRaw,pow_zero,one_mul,zero_add]
        conv_lhs => rw [←Nat.mul_div_cancel' hd]
        simpa using scaled_raw_mul p 1 0 ((r*C+u)/p) U
      rw [he,List.length_cons,pow_succ']
      exact Nat.mul_dvd_mul_left p (ih _ hn)
    · simp [scaledFailure,hd] at h

def rescaleFixture : List (ℕ×ℕ) := [(15,8),(33,100),(161,19818),(710489,11314125647)]
theorem rescaled_fixture : scaledFailure 2 0 rescaleFixture=none ∧
    scaledRaw 2 0 0 rescaleFixture=199911259440 ∧
    scaledFailure 2 0 [(15,8),(33,100),(161,19818),(710489,8852281262)]=some 3 := by decide +kernel
#print axioms scaled_failure_exact
#print axioms scaled_success_exact
#print axioms rescaled_fixture
end Erdos287
