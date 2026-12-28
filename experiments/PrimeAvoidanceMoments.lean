import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
def primeHitCount (P:Finset ℕ) (d:ℕ):ℝ:=∑ q∈P, (if q∣d then 1 else 0)
noncomputable def primeReciprocalMean (P:Finset ℕ):ℝ:=∑ q∈P, (1:ℝ)/q
/-- Exact first and second moment counts rely only on divisibility
and coprimality, not independence of the individual integers. -/
theorem multiple_count_Icc (H q:ℕ) (hq:0<q):
    ((Finset.Icc 1 H).filter (fun d=>q∣d)).card=H/q := by
  let F:Finset ℕ:=(Finset.Icc 1 (H/q)).image (fun d=>q*d)
  have he:F=(Finset.Icc 1 H).filter (fun d=>q∣d):=by
    ext d
    constructor
    · intro hd
      obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hd
      obtain ⟨hlo,hhi⟩:=Finset.mem_Icc.mp hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by exact Nat.mul_pos hq hlo,by
        have h: m*q≤H:=(Nat.le_div_iff_mul_le hq).1 hhi
        simpa [mul_comm] using h⟩,dvd_mul_right _ _⟩
    · intro hd
      obtain ⟨hm,hdiv⟩:=Finset.mem_filter.mp hd
      obtain ⟨m,rfl⟩:=hdiv
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hm
      refine Finset.mem_image.mpr ⟨m,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
      · by_contra! hh
        have :m=0:=by omega
        simp [this] at hl
      · apply (Nat.le_div_iff_mul_le hq).2
        simpa [mul_comm] using hu
  rw [←he,Finset.card_image_of_injective _ (fun x y h=>Nat.eq_of_mul_eq_mul_left hq h),Nat.card_Icc]
  simp

theorem hit_first_moment (H:ℕ) (P:Finset ℕ) (hp:∀ q∈P,0<q):
    ∑ d∈Finset.Icc 1 H,primeHitCount P d = ∑ q∈P,((H/q:ℕ):ℝ) := by
  unfold primeHitCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [←Finset.sum_filter]
  simp [multiple_count_Icc H q (hp q hq)]

theorem hit_pair_moment (H:ℕ) (P:Finset ℕ) (q r:ℕ) (hq:q.Prime) (hr:r.Prime):
    ∑ d∈Finset.Icc 1 H,((if q∣d then 1 else 0):ℝ)*(if r∣d then 1 else 0) =
      if q=r then ((H/q:ℕ):ℝ) else ((H/(q*r):ℕ):ℝ) := by
  by_cases h:q=r
  · subst r
    simp only [if_pos rfl]
    have he:∀ d:ℕ,((if q∣d then 1 else 0):ℝ)*(if q∣d then 1 else 0)=if q∣d then 1 else 0:=by intro d;split <;> simp_all
    simp only [he]
    rw [←Finset.sum_filter]
    simp [multiple_count_Icc H q hq.pos]
  · simp only [if_neg h]
    have hc: q.Coprime r:=(Nat.coprime_primes hq hr).2 h
    have he:∀ d:ℕ,((if q∣d then 1 else 0):ℝ)*(if r∣d then 1 else 0)=if q*r∣d then 1 else 0:=by
      intro d
      have hiff:q*r∣d↔q∣d∧r∣d:=⟨fun hh=>⟨(dvd_mul_right q r).trans hh,(dvd_mul_left r q).trans hh⟩,fun hh=>hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
      by_cases a:q∣d <;> by_cases b:r∣d <;> simp [hiff,a,b]
    simp only [he]
    rw [←Finset.sum_filter]
    simp [multiple_count_Icc H (q*r) (Nat.mul_pos hq.pos hr.pos)]
#print axioms multiple_count_Icc
#print axioms hit_first_moment
#print axioms hit_pair_moment
end Erdos287
