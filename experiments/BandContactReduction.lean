import BandHeightNumeratorBudget
import Mathlib.Data.Finset.Image
import GapLowerSpan
import GapLogRatio
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped BigOperators
namespace Erdos287

/-- Uniform positive endpoint ratio comes from the existing exact
gap-log theorem, without any additional assumption on the list. -/
theorem counterexample_fixed_band (a M:ℕ) (ys:List ℕ)
    (h:Counterexample (a::ys)) (hM:(a::ys).getLast (by simp)=M):
    (1/8:ℝ)*(M:ℝ)≤a := by
  have ha:0<a:=by have := h.2.1 a (by simp); omega
  have hpos:∀ d∈a::ys,0<d:=fun d hd=>by have := h.2.1 d hd;omega
  have hr:=gap_minimum_exp_bound a ys ha h.2.2.1 ((unitSum_one_iff _ hpos).mpr h.2.2.2)
  rw [hM] at hr
  have hx:Real.exp 2<8:=by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_pos 1,Real.exp_one_lt_d9]
  have hh:M<8*a:=by exact_mod_cast hr.trans_lt (mul_lt_mul_of_pos_right hx (by exact_mod_cast ha : (0:ℝ)<a))
  have hq:(M:ℝ)<8*(a:ℝ):=by exact_mod_cast hh
  linarith

/-- Positive selected row in an original counterexample belongs to
the height-sensitive union of exceptional primes. This eliminates
the lower endpoint ratio hypothesis from the finite transfer. -/
theorem counterexample_band_retained_exception (a M p Q:ℕ) (ys:List ℕ)
    (P:Finset ℕ) [Fact p.Prime]
    (h:Counterexample (a::ys)) (hM:(a::ys).getLast (by simp)=M)
    (hpP:p∈P) (hpM:p≤M) (hsq:M<p*p) (hQ:M/p≤Q)
    (hsel:∃ d∈a::ys,p∣d) :
    p∈(Finset.Icc 1 Q).biUnion (fun H=>possibleBadPrimes P (numeratorValues (strictBand (1/16) H) (Nat.lcmUpto H))) := by
  classical
  let xs:=a::ys
  let A:=xs.toFinset
  have hp:Nat.Prime p:=Fact.out
  have hg:=h.2.2.1
  have hpos:∀ d∈xs,0<d:=fun d hd=>by have := h.2.1 d hd;omega
  have ha0:0<a:=hpos a (by simp [xs])
  have hmin:∀ d∈xs,a≤d:=by
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact le_rfl
    · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hg)).1 _ hd).le
  have hlast:(a::ys)[ys.length]'(by simp)=M:=by
    have hh:=List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hM
  have hmax:∀ d∈xs,d≤M:=by
    intro d hd
    obtain ⟨j,hj,heq⟩:=List.mem_iff_getElem.mp hd
    have hh:=gap_index_distance (a::ys) hg j ys.length (by simpa [xs] using hj) (by simp)
    rw [hlast,heq] at hh
    omega
  have hMmem:M∈xs:=hM ▸ List.getLast_mem (by simp [xs])
  have hM0:0<M:=hpos _ hMmem
  have hA:∀ n∈A,0<n ∧ a≤n ∧ n≤M:=by
    intro n hn
    have hm: n∈xs:=List.mem_toFinset.mp hn
    exact ⟨hpos n hm,hmin n hm,hmax n hm⟩
  have hsum:(∑ n∈A,(1:ℚ)/n)=1:=by
    rw [List.sum_toFinset _ (smallGaps_nodup _ hg)]
    exact (unitSum_one_iff _ hpos).mpr h.2.2.2
  have hpass:(∑ n∈A,Nat.lcmUpto M/n)%p=0:=by
    have hq: (∑ n∈A,((Nat.lcmUpto M/n:ℕ):ℚ))=(Nat.lcmUpto M:ℚ):=by
      calc
        _=(∑ n∈A,(1:ℚ)/n)*(Nat.lcmUpto M:ℚ):=by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n hn
          have hnq:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
          have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(hA n hn).1,(hA n hn).2.2⟩)
          have he:((Nat.lcmUpto M/n:ℕ):ℚ)*(n:ℚ)=Nat.lcmUpto M:=by exact_mod_cast Nat.div_mul_cancel hd
          field_simp
          linarith
        _=_:=by rw [hsum,one_mul]
    have hn:(∑ n∈A,Nat.lcmUpto M/n)=Nat.lcmUpto M:=by rw [←Nat.cast_sum] at hq; exact_mod_cast hq
    rw [hn]
    exact Nat.mod_eq_zero_of_dvd (Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hp.pos,hpM⟩))
  have hnon:(ordinaryRowCofactors A p).Nonempty:=by
    obtain ⟨d,hd,hpd⟩:=hsel
    refine ⟨d/p,?_⟩
    apply (ordinary_row_image_mem A p (d/p) hp.pos).mpr
    rw [Nat.mul_div_cancel' hpd]
    exact List.mem_toFinset.mpr hd
  exact actual_selected_prime_band_exception A P a M p Q (1/16) (1/8) Nat.lcmUpto
    (by norm_num) (by norm_num) hM0 (counterexample_fixed_band a M ys h hM) hpP hpM hsq hQ hA
    (Nat.lcmUpto_pos _) (fun c hc=>Finset.dvd_lcm (f:=id) (Finset.mem_filter.mp hc).1) hpass hnon

#print axioms counterexample_fixed_band
#print axioms counterexample_band_retained_exception
end Erdos287

namespace Erdos287
/-- Two bad-label fiber budgets, proved independently of the
earlier finite certificate modules. -/
theorem band_bad_label_fiber_bound (C E:Finset ℕ) (f:ℕ→ℕ) (B:ℕ)
    (h:∀ p∈E,(C.filter (fun i=>f i=p)).card≤B) :
    (C.filter (fun i=>f i∈E)).card≤E.card*B := by
  classical
  have he:C.filter (fun i=>f i∈E)=E.biUnion (fun p=>C.filter (fun i=>f i=p)):=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨hi,hf⟩; exact ⟨f i,hf,hi,rfl⟩
    · rintro ⟨p,hp,hi,he⟩; exact ⟨hi,he ▸ hp⟩
  rw [he]
  calc
    _≤∑ p∈E,(C.filter (fun i=>f i=p)).card:=Finset.card_biUnion_le
    _≤∑ _p∈E,B:=Finset.sum_le_sum h
    _=_:=by simp

theorem band_two_bad_label_survivor (C E:Finset ℕ) (f g:ℕ→ℕ) (B:ℕ)
    (hf:∀ p∈E,(C.filter (fun i=>f i=p)).card≤B)
    (hg:∀ p∈E,(C.filter (fun i=>g i=p)).card≤B)
    (hC:2*(E.card*B)<C.card):
    ∃ i∈C,f i∉E ∧ g i∉E := by
  classical
  by_contra! h
  have hcov:C⊆C.filter (fun i=>f i∈E) ∪ C.filter (fun i=>g i∈E):=by
    intro i hi
    by_cases hh:f i∈E
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h i hi hh⟩)
  have hh:=(Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h1:=band_bad_label_fiber_bound C E f B hf
  have h2:=band_bad_label_fiber_bound C E g B hg
  omega

/-- The height-sensitive bad-prime set is itself a subset of the
candidate primes. -/
theorem band_bad_prime_subset (P:Finset ℕ) (Q:ℕ) :
    (Finset.Icc 1 Q).biUnion (fun H=>possibleBadPrimes P (numeratorValues (strictBand (1/16) H) (Nat.lcmUpto H)))⊆P := by
  intro p hp
  obtain ⟨H,hH,hh⟩:=Finset.mem_biUnion.mp hp
  exact (Finset.mem_filter.mp hh).1

/-- Direct end-to-end finite contact obstruction using the uniform
height-specific exceptional set. This does not assume a bound
on the least denominator. -/
theorem band_entropy_contacts_exclude (a M Q:ℕ) (ys:List ℕ)
    (P C:Finset ℕ) (f g:ℕ→ℕ)
    (h:Counterexample (a::ys)) (hm:(a::ys).getLast (by simp)=M)
    (hP:∀ p∈P,p.Prime ∧ p≤M ∧ M<p*p ∧ M/p≤Q)
    (hleft:∀ i∈C,f i∈P ∧ f i∣i)
    (hright:∀ i∈C,g i∈P ∧ g i∣i+1)
    (hF:∀ p∈P,(C.filter (fun i=>f i=p)).card≤Q)
    (hG:∀ p∈P,(C.filter (fun i=>g i=p)).card≤Q)
    (hinterval:∀ i∈C,a ≤ i ∧ i+1≤M)
    (hcount:2*((Finset.Icc 1 Q).biUnion (fun H=>possibleBadPrimes P
      (numeratorValues (strictBand (1/16) H) (Nat.lcmUpto H)))).card*Q<C.card) : False := by
  classical
  let Bad:=(Finset.Icc 1 Q).biUnion (fun H=>possibleBadPrimes P
      (numeratorValues (strictBand (1/16) H) (Nat.lcmUpto H)))
  have hsub:Bad⊆P:=band_bad_prime_subset P Q
  have hb:2*(Bad.card*Q)<C.card:=by simpa [Bad,mul_assoc] using hcount
  obtain ⟨i,hi,hf,hg⟩:=band_two_bad_label_survivor C Bad f g Q (fun p hp=>hF p (hsub hp)) (fun p hp=>hG p (hsub hp)) hb
  have hm':M∈a::ys:=hm ▸ List.getLast_mem (by simp)
  have hpair:i∈a::ys ∨ i+1∈a::ys:=by
    by_cases h1:i=a
    · left; simp [h1]
    by_cases h2:i+1=M
    · right; simpa [h2] using hm'
    exact gap_two_internal_hit (a::ys) i h.2.2.1 ⟨a,by simp,by have := (hinterval i hi).1;omega⟩ ⟨M,hm',by have := (hinterval i hi).2;omega⟩
  rcases hpair with h1|h2
  · obtain ⟨hpP,hd⟩:=hleft i hi
    obtain ⟨hp,hpM,hsq,hQ⟩:=hP _ hpP
    letI:Fact (f i).Prime:=⟨hp⟩
    exact hf (counterexample_band_retained_exception a M (f i) Q ys P h hm hpP hpM hsq hQ ⟨i,h1,hd⟩)
  · obtain ⟨hpP,hd⟩:=hright i hi
    obtain ⟨hp,hpM,hsq,hQ⟩:=hP _ hpP
    letI:Fact (g i).Prime:=⟨hp⟩
    exact hg (counterexample_band_retained_exception a M (g i) Q ys P h hm hpP hpM hsq hQ ⟨i+1,h2,hd⟩)
#print axioms band_bad_prime_subset
#print axioms band_entropy_contacts_exclude
end Erdos287
