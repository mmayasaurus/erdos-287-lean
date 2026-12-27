import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- Pair each large divisor with its small complementary divisor.
The two parts have at most s elements when s² bounds n. -/
theorem divisor_card_square_budget (n s:ℕ) (hn:0<n) (hs:n≤s*s):
    n.divisors.card≤2*s := by
  classical
  let A:=n.divisors.filter (fun d=>d≤s)
  let B:=n.divisors.filter (fun d=>s<d)
  have hA:A⊆Finset.Icc 1 s:=by
    intro d hd
    obtain ⟨hm,hle⟩:=Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,hle⟩
  have hB:B.image (fun d=>n/d)⊆Finset.Icc 1 s:=by
    intro d hd
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hd
    obtain ⟨hem,hes⟩:=Finset.mem_filter.mp he
    have he0:=Nat.pos_of_mem_divisors hem
    have hdiv:=Nat.dvd_of_mem_divisors hem
    have hmul:=Nat.div_mul_cancel hdiv
    have hpos:0<n/e:=Nat.div_pos (Nat.le_of_dvd hn hdiv) he0
    have hle:n/e≤s:=by
      by_contra! hgt
      nlinarith
    exact Finset.mem_Icc.mpr ⟨hpos,hle⟩
  have hinj:Set.InjOn (fun d:ℕ=>n/d) B:=by
    intro d hd e he heq
    have hd':d∈n.divisors:=(Finset.mem_filter.mp hd).1
    have he':e∈n.divisors:=(Finset.mem_filter.mp he).1
    have h1:=Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd')
    have h2:=Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he')
    change n/d=n/e at heq
    rw [←heq] at h2
    have hp:0<n/d:=Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd')) (Nat.pos_of_mem_divisors hd')
    exact Nat.eq_of_mul_eq_mul_left hp (h1.trans h2.symm)
  have ha:=Finset.card_le_card hA
  have hb:=Finset.card_le_card hB
  rw [Finset.card_image_of_injOn hinj] at hb
  have hI:(Finset.Icc 1 s).card=s:=by simp
  rw [hI] at ha hb
  have hp:n.divisors=A∪B:=by
    ext d; simp [A,B];omega
  rw [hp]
  have hh:=Finset.card_union_le A B
  omega

/-- At the least coefficient, distinct compatible neighbors require
distinct positive divisors. This applies even to a sparse graph. -/
theorem peng_neighbor_coefficient_budget (a s:ℕ) (J:Finset ℕ)
    (ha:0<a) (hs:a≤s*s) (h:∀ b∈J,a<b∧(b-a)∣a):
    J.card≤2*s := by
  have hinj:Set.InjOn (fun b:ℕ=>b-a) J:=by
    intro b hb c hc he
    change b-a=c-a at he
    have :=(h b hb).1
    have :=(h c hc).1
    omega
  have hsub:J.image (fun b=>b-a)⊆a.divisors:=by
    intro d hd
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(h b hb).2,ha.ne'⟩
  have hh:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hh
  exact hh.trans (divisor_card_square_budget a s ha hs)

/-- The exact group moment bottleneck from Peng Proposition 3.1:
even with no errors, diagonal mass must fit the strict margin. -/
theorem peng_145_ideal_diagonal (T:ℝ) (hT:0<T)
    (h:145/T+2/(0.53835:ℝ)<145/39):
    47000<T := by
  have he:145/T<145/39-2/(0.53835:ℝ):=by linarith
  have hh:145<(145/39-2/(0.53835:ℝ))*T:=(div_lt_iff₀ hT).mp he
  norm_num at hh
  linarith
#print axioms divisor_card_square_budget
#print axioms peng_neighbor_coefficient_budget
#print axioms peng_145_ideal_diagonal
end Erdos287
