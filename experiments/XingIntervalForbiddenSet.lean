import XingIntervalTopRowBudget
import XingForbiddenGeometry
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Precisely the positions ruled out by the short maximal-prime-power
row bound. The row uses its actual short cofactor cap K≤J and the exact
cofactor mass upper bound in the physical interval. -/
def xingIntervalForbidden (a M Y J:ℕ):Finset ℕ :=
  (Finset.Icc a M).filter fun n=>∃ p e K:ℕ,p.Prime∧0<e∧Y<p^e∧p^e≤M∧
    M<p^(e+1)∧0<K∧K≤J∧M/p^e≤K∧K<p∧(∑ j∈(Finset.Icc 1 K).filter (fun j=>a≤p^e*j∧p^e*j≤M),Nat.lcmUpto K/j)<p∧p^e∣n

theorem xing_interval_forbidden_disjoint (A:Finset ℕ) (a M Y J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJ:0<J) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    Disjoint A (xingIntervalForbidden a M Y J) := by
  apply Finset.disjoint_left.mpr
  intro n hn hf
  obtain ⟨p,e,K,hp',he,hy,hm,hmax,hK,hKJ,hj,hjp,hsmall,hd⟩:=(Finset.mem_filter.mp hf).2
  exact xing_interval_top_row_budget A a Y M p e K ha hY0 hY hp' he hy hm hj hjp (hKJ.trans hJM)
    (fun x hx=>Finset.mem_Icc.mp (hA hx)) hsmall hp n hn hd

/-- The same grid which excludes the high arithmetic digits excludes
the forbidden sites themselves. The neighbor sieve excludes their
contacts, so the remaining odd reserve is a genuine independent cube. -/
theorem xing_interval_forbidden_protection (a M Y J n:ℕ)
    (ha:0<a) (hY0:0<Y) (hn:0<n) (hd:n∣xingOddLCM Y)
    (hcontact:∀ p e j:ℕ,p.Prime→0<e→p^e≤M→0<j→j≤J→n-1≠j*p^e∧n+1≠j*p^e):
    n∉xingIntervalForbidden a M Y J ∧ n-1∉xingIntervalForbidden a M Y J ∧ n+1∉xingIntervalForbidden a M Y J := by
  refine ⟨?_,?_,?_⟩
  · intro H
    obtain ⟨p,e,K,hp,he,hy,hm,hmax,hK,hKJ,hj,hjp,hsmall,hdiv⟩:=(Finset.mem_filter.mp H).2
    have hQ:=xing_odd_lcm_pos Y
    have hval: e≤(xingOddLCM Y).factorization p:=(hp.pow_dvd_iff_le_factorization hQ.ne').mp (hdiv.trans hd)
    exact (not_le_of_gt hy) ((Nat.pow_le_pow_right hp.pos hval).trans (xing_odd_lcm_power_bound Y p hp hY0))
  · intro H
    obtain ⟨p,e,K,hp,he,hy,hm,hmax,hK,hKJ,hj,hjp,hsmall,j,hj'⟩:=(Finset.mem_filter.mp H).2
    have hpos:0<n-1:=ha.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).1
    have hj0:0<j:=by
      by_contra! H
      have heq:j=0:=by omega
      simp [heq] at hj'
      omega
    have hjM:j≤M/p^e:=(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rw [Nat.mul_comm,←hj'];exact (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).2)
    exact (hcontact p e j hp he hm hj0 (hjM.trans (hj.trans hKJ))).1 (by simpa [Nat.mul_comm] using hj')
  · intro H
    obtain ⟨p,e,K,hp,he,hy,hm,hmax,hK,hKJ,hj,hjp,hsmall,j,hj'⟩:=(Finset.mem_filter.mp H).2
    have hj0:0<j:=by
      by_contra! H
      have heq:j=0:=by omega
      simp [heq] at hj'
    have hjM:j≤M/p^e:=(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rw [Nat.mul_comm,←hj'];exact (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).2)
    exact (hcontact p e j hp he hm hj0 (hjM.trans (hj.trans hKJ))).2 (by simpa [Nat.mul_comm] using hj')

#print axioms xing_interval_forbidden_disjoint
#print axioms xing_interval_forbidden_protection
end
end Erdos287
