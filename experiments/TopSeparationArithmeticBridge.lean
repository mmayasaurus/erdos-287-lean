import TopCarrierEndpointCount
open scoped BigOperators
namespace Erdos287

/-- The precise adjacent-power Diophantine assertion sufficient
for separating the uppermost high carrier set. No analytic
assertion is assumed by default. -/
theorem separated_top_from_power_gap (P:Finset ℕ) (t:ℕ→ℕ) (M a B L:ℕ)
    (ha:0<a)
    (hP:∀ p∈P,p.Prime ∧ 1≤t p ∧ t p≤L ∧ M≤B*p^t p)
    (hgap:∀ p∈P,∀ q∈P,p≠q → ∀ (i j u v:ℕ),
      (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
      (M ≤ B*p^i) → (M ≤ B*q^j) → (u*p^i+1 ≠ v*q^j)) :
    separatedHoles (highCarrierSupport (Finset.Icc a M) P (fun p=>p^t p)) := by
  classical
  intro n hn hm
  obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hn
  obtain ⟨q,hq,hmq⟩:=Finset.mem_biUnion.mp hm
  obtain ⟨hnI,hnd⟩:=Finset.mem_filter.mp hnp
  obtain ⟨hmI,hmd⟩:=Finset.mem_filter.mp hmq
  have hnpos:0<n:=ha.trans_le (Finset.mem_Icc.mp hnI).1
  have hpp:=(hP p hp).1
  have hqp:=(hP q hq).1
  obtain ⟨u,hu⟩:=hnd
  obtain ⟨v,hv⟩:=hmd
  change n=p^t p*u at hu
  change n+1=q^t q*v at hv
  have hu0:0<u:=by
    by_contra! h
    have he:u=0:=by omega
    rw [he,mul_zero] at hu
    omega
  have hv0:0<v:=by
    by_contra! h
    have he:v=0:=by omega
    rw [he,mul_zero] at hv
    omega
  have huB:u≤B:=by
    have hh:p^t p*u≤p^t p*B:=by
      rw [←hu,Nat.mul_comm (p^t p)]
      exact (Finset.mem_Icc.mp hnI).2.trans (hP p hp).2.2.2
    exact Nat.le_of_mul_le_mul_left hh (pow_pos hpp.pos _)
  have hvB:v≤B:=by
    have hh:q^t q*v≤q^t q*B:=by
      rw [←hv,Nat.mul_comm (q^t q)]
      exact (Finset.mem_Icc.mp hmI).2.trans (hP q hq).2.2.2
    exact Nat.le_of_mul_le_mul_left hh (pow_pos hqp.pos _)
  by_cases he:p=q
  · subst q
    have hh:=Nat.dvd_sub (show p^t p∣n+1 from ⟨v,hv⟩) (show p^t p∣n from ⟨u,hu⟩)
    rw [show n+1-n=1 by omega] at hh
    have hp1:1<p^t p:=by
      have ht:p^1≤p^t p:=Nat.pow_le_pow_right hpp.pos (hP p hp).2.1
      simpa using hpp.one_lt.trans_le (by simpa using ht)
    exact (not_le_of_gt hp1) (Nat.le_of_dvd (by decide) hh)
  · apply hgap p hp q hq he (t p) (t q) u v (hP p hp).2.1 (hP p hp).2.2.1
      (hP q hq).2.1 (hP q hq).2.2.1 hu0 huB hv0 hvB (hP p hp).2.2.2 (hP q hq).2.2.2
    simpa [Nat.mul_comm] using (show p^t p*u+1=q^t q*v by omega)
#print axioms separated_top_from_power_gap
end Erdos287
