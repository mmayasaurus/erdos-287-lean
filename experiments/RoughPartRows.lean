module
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Prime.Basic
@[expose] public section
namespace Erdos287

/-- For a bounded divisor threshold, prime power divisibility above the
cofactor budget is exactly the same for the threshold and any candidate. -/
theorem bounded_divisor_large_pow_iff (a C t d p e : ℕ)
    (ha : 0<a) (hd : a≤d) (ht : t≤C*a) (htp : 0<t)
    (hdt : d∣t) (hp : p.Prime) (hC : C<p) :
    p^e∣d ↔ p^e∣t := by
  constructor
  · intro h
    exact dvd_trans h hdt
  · intro h
    obtain ⟨k,hk⟩ := hdt
    have hkpos : 0<k := by
      by_contra! hn
      have hz : k=0 := by omega
      simp [hk,hz] at htp
    have hkle : k≤C := by
      by_contra! hn
      have h1 : a*C<a*k := Nat.mul_lt_mul_of_pos_left hn ha
      have h2 : a*k≤d*k := Nat.mul_le_mul_right k hd
      rw [hk] at ht
      rw [Nat.mul_comm C a] at ht
      omega
    have hnd : ¬p∣k := by
      intro hh
      have := Nat.le_of_dvd hkpos hh
      omega
    have hcop : (p^e).Coprime k := (hp.coprime_pow_of_not_dvd (m:=e) hnd).symm
    rw [hk] at h
    exact hcop.dvd_of_dvd_mul_right h

theorem bounded_divisor_row_same_large_pow (a C t d f p e : ℕ)
    (ha : 0<a) (hd : a≤d) (hf : a≤f) (ht : t≤C*a) (htp : 0<t)
    (hdt : d∣t) (hft : f∣t) (hp : p.Prime) (hC : C<p) :
    p^e∣d ↔ p^e∣f :=
  (bounded_divisor_large_pow_iff a C t d p e ha hd ht htp hdt hp hC).trans
    (bounded_divisor_large_pow_iff a C t f p e ha hf ht htp hft hp hC).symm

/-- A walk through bounded divisor groups preserves all high prime powers. -/
def boundedRowWalk (a C : ℕ) : ℕ→List (ℕ×ℕ)→Prop
  | _,[]=>True
  | d,(t,f)::rest=>a≤d ∧ a≤f ∧ 0<t ∧ t≤C*a ∧ d∣t ∧ f∣t ∧ boundedRowWalk a C f rest

def boundedRowEnd (d : ℕ) : List (ℕ×ℕ)→ℕ
  | []=>d
  | (_,f)::rest=>boundedRowEnd f rest

theorem bounded_row_walk_large_pow (a C d p e : ℕ) (L : List (ℕ×ℕ))
    (ha : 0<a) (hp : p.Prime) (hC : C<p) (h : boundedRowWalk a C d L) :
    p^e∣d ↔ p^e∣boundedRowEnd d L := by
  induction L generalizing d with
  | nil=>rfl
  | cons z L ih=>
    rcases z with ⟨t,f⟩
    rcases h with ⟨hd,hf,htp,ht,hdt,hft,hr⟩
    exact (bounded_divisor_row_same_large_pow a C t d f p e ha hd hf ht htp hdt hft hp hC).trans (ih f hr)

/-- A component carrying a prime above the row budget cannot contain two
physical neighbors; coupling it to other components is essential. -/
theorem bounded_row_walk_not_neighbors (a C d p : ℕ) (L : List (ℕ×ℕ))
    (ha : 0<a) (hp : p.Prime) (hC : C<p) (hd : p∣d)
    (h : boundedRowWalk a C d L) : boundedRowEnd d L ≠ d+1 := by
  intro he
  have hf := (bounded_row_walk_large_pow a C d p 1 L ha hp hC h).mp (by simpa using hd)
  rw [he,pow_one] at hf
  have h1 : p∣1 := by
    have hsub := Nat.dvd_sub hf hd
    simpa using hsub
  exact hp.not_dvd_one h1
#print axioms bounded_divisor_large_pow_iff
#print axioms bounded_row_walk_large_pow
#print axioms bounded_row_walk_not_neighbors
end Erdos287

namespace Erdos287
/-- Two arithmetic pairs, coupled by three local gap inequalities, force
the middle variable to be at least one half. -/
theorem cross_row_gap_half (a b c d e : ℚ)
    (h1 : a+d=1) (h2 : b+e=1)
    (hg1 : 1≤a+b) (hg2 : 1≤d+c) (hg3 : 1≤c+e) :
    1/2≤c := by linarith

theorem cross_row_gap_half_rigid (a b c d e : ℚ)
    (h1 : a+d=1) (h2 : b+e=1)
    (hg1 : 1≤a+b) (hg2 : 1≤d+c) (hg3 : 1≤c+e)
    (hc : c=1/2) : a=1/2 ∧ b=1/2 ∧ d=1/2 ∧ e=1/2 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem cross_row_gap_forces_middle (a b c d e : ℚ)
    (h1 : a+d=1) (h2 : b+e=1)
    (hg1 : 1≤a+b) (hg2 : 1≤d+c) (hg3 : 1≤c+e)
    (hc : c=0∨c=1) : c=1 := by
  rcases hc with h|h
  · have := cross_row_gap_half a b c d e h1 h2 hg1 hg2 hg3
    linarith
  · exact h

/-- For n≥6 the bounded divisor rows at 2n and 2(n+1) contain exactly
their two intended sites, even if all other interval candidates are present. -/
theorem doubled_row_two_sites (n d : ℕ) (hn : 6≤n) (hd : n-1≤d) :
    d∣2*n ↔ d=n∨d=2*n := by
  constructor
  · rintro ⟨k,hk⟩
    have hdp : 0<d := by omega
    have hkp : 0<k := by
      by_contra! h
      have hz : k=0 := by omega
      simp [hz] at hk <;> omega
    have hkle : k≤2 := by
      by_contra! h
      have hm : d*3≤d*k := Nat.mul_le_mul_left d (by omega)
      omega
    have hc : k=1∨k=2 := by omega
    rcases hc with rfl|rfl
    · simp only [Nat.mul_one] at hk
      omega
    · omega
  · intro he
    rcases he with h|h
    · rw [h]
      exact Nat.dvd_mul_left n 2
    · rw [h]

theorem second_doubled_row_two_sites (n d : ℕ) (hn : 8≤n) (hd : n-1≤d) :
    d∣2*(n+1) ↔ d=n+1∨d=2*(n+1) := by
  constructor
  · rintro ⟨k,hk⟩
    have hdp : 0<d := by omega
    have hkp : 0<k := by
      by_contra! h
      have hz : k=0 := by omega
      simp [hz] at hk <;> omega
    have hkle : k≤2 := by
      by_contra! h
      have hm : d*3≤d*k := Nat.mul_le_mul_left d (by omega)
      omega
    have hc : k=1∨k=2 := by omega
    rcases hc with rfl|rfl
    · simp only [Nat.mul_one] at hk
      omega
    · omega
  · rintro (rfl|rfl)
    · exact dvd_mul_left (n+1) 2
    · exact dvd_rfl
#print axioms cross_row_gap_half
#print axioms cross_row_gap_half_rigid
#print axioms cross_row_gap_forces_middle
#print axioms doubled_row_two_sites
#print axioms second_doubled_row_two_sites
end Erdos287

namespace Erdos287
/-- Scaling a fixed divisor group by a prime larger than every possible
complementary factor introduces no new candidates. The interval is expressed
without rounding as 7p≤2d and 4d≤39p. -/
theorem scaled_divisor_group_iff (p d t : ℕ)
    (hp : p.Prime) (hp60 : 60<p) (hd : 7*p≤2*d) (hu : 4*d≤39*p)
    (htp : 0<t) (ht : t≤210) :
    d∣t*p ↔ ∃ k : ℕ, 4≤k ∧ k≤9 ∧ d=k*p ∧ k∣t := by
  constructor
  · intro h
    have hpp : p∣d := by
      obtain ⟨m,hm⟩ := h
      have hmle : m≤60 := by
        by_contra! hbad
        have hx : 61*d≤m*d := Nat.mul_le_mul_right d (by omega)
        have hy : t*p≤210*p := Nat.mul_le_mul_right p ht
        have hz : 61*(2*d)≤2*(t*p) := by
          rw [hm]
          have he : m*d=d*m := Nat.mul_comm m d
          omega
        omega
      have hpd : p∣d*m := by rw [←hm]; exact Nat.dvd_mul_left p t
      rcases hp.dvd_mul.mp hpd with hpd|hpm
      · exact hpd
      · have hmpos : 0<m := by
          by_contra! hzero
          have hz : m=0 := by omega
          simp [hz, Nat.ne_of_gt htp, hp.ne_zero] at hm
        have := Nat.le_of_dvd hmpos hpm
        omega
    obtain ⟨k,hk⟩ := hpp
    have hkp : d=k*p := by rw [hk,Nat.mul_comm]
    have hlo : 4≤k := by
      by_contra! hh
      have hmul : k*p≤3*p := Nat.mul_le_mul_right p (by omega)
      rw [←hkp] at hmul
      have := hp.pos
      omega
    have hhi : k≤9 := by
      by_contra! hh
      have hmul : 10*p≤k*p := Nat.mul_le_mul_right p (by omega)
      rw [←hkp] at hmul
      have := hp.pos
      omega
    refine ⟨k,hlo,hhi,hkp,?_⟩
    rw [hkp] at h
    exact (Nat.mul_dvd_mul_iff_right hp.pos).mp h
  · rintro ⟨k,_,_,rfl,hk⟩
    exact (Nat.mul_dvd_mul_iff_right hp.pos).mpr hk

theorem scaled_triple_patterns (p d : ℕ)
    (hp : p.Prime) (hp60 : 60<p) (hl : 7*p≤2*d) (hu : 4*d≤39*p) :
    (d∣210*p ↔ d=5*p∨d=6*p∨d=7*p) ∧
    (d∣84*p ↔ d=4*p∨d=6*p∨d=7*p) ∧
    (d∣140*p ↔ d=4*p∨d=5*p∨d=7*p) ∧
    (d∣60*p ↔ d=4*p∨d=5*p∨d=6*p) := by
  have aux (t : ℕ) (htp : 0<t) (ht : t≤210) :
      d∣t*p ↔ ∃ k : ℕ, 4≤k ∧ k≤9 ∧ d=k*p ∧ k∣t :=
    scaled_divisor_group_iff p d t hp hp60 hl hu htp ht
  constructor
  · rw [aux 210 (by decide) (by decide)]
    constructor
    · rintro ⟨k,h1,h2,h3,h4⟩
      interval_cases k <;> norm_num at h4 <;> aesop
    · rintro (h|h|h)
      · exact ⟨5,by decide,by decide,h,by decide⟩
      · exact ⟨6,by decide,by decide,h,by decide⟩
      · exact ⟨7,by decide,by decide,h,by decide⟩
  constructor
  · rw [aux 84 (by decide) (by decide)]
    constructor
    · rintro ⟨k,h1,h2,h3,h4⟩
      interval_cases k <;> norm_num at h4 <;> aesop
    · rintro (h|h|h)
      · exact ⟨4,by decide,by decide,h,by decide⟩
      · exact ⟨6,by decide,by decide,h,by decide⟩
      · exact ⟨7,by decide,by decide,h,by decide⟩
  constructor
  · rw [aux 140 (by decide) (by decide)]
    constructor
    · rintro ⟨k,h1,h2,h3,h4⟩
      interval_cases k <;> norm_num at h4 <;> aesop
    · rintro (h|h|h)
      · exact ⟨4,by decide,by decide,h,by decide⟩
      · exact ⟨5,by decide,by decide,h,by decide⟩
      · exact ⟨7,by decide,by decide,h,by decide⟩
  · rw [aux 60 (by decide) (by decide)]
    constructor
    · rintro ⟨k,h1,h2,h3,h4⟩
      interval_cases k <;> norm_num at h4 <;> aesop
    · rintro (h|h|h)
      · exact ⟨4,by decide,by decide,h,by decide⟩
      · exact ⟨5,by decide,by decide,h,by decide⟩
      · exact ⟨6,by decide,by decide,h,by decide⟩
#print axioms scaled_divisor_group_iff
#print axioms scaled_triple_patterns
end Erdos287
