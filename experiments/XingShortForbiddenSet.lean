import XingLogTopShortRow
import XingForbiddenGeometry
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Precisely the positions ruled out by the short maximal-prime-power
row bound. The threshold is explicit in the base prime, rather than
an unproved assertion that every short power row is empty. -/
def xingShortForbidden (a M Y J:ℕ):Finset ℕ :=
  (Finset.Icc a M).filter fun n=>∃ p e:ℕ,p.Prime∧0<e∧Y<p^e∧p^e≤M∧
    M<p^(e+1)∧M/p^e≤J∧J<p∧7*(J:ℝ)<Real.log (p:ℝ)∧p^e∣n

theorem xing_short_forbidden_disjoint (A:Finset ℕ) (a M Y J:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hJ:0<J) (hJM:J≤M)
    (hA:A⊆Finset.Icc a M)
    (hp:Nat.lcmUpto M/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto M/n):
    Disjoint A (xingShortForbidden a M Y J) := by
  apply Finset.disjoint_left.mpr
  intro n hn hf
  obtain ⟨p,e,hp',he,hy,hm,hmax,hj,hjp,hlog,hd⟩:=(Finset.mem_filter.mp hf).2
  exact xing_log_top_short_row A Y M p e J hY0 hY hp' he hy hm hj hjp hJM hJ hlog
    (fun x hx=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hx)).1,(Finset.mem_Icc.mp (hA hx)).2⟩) hp n hn hd

/-- The same grid which excludes the high arithmetic digits excludes
the forbidden sites themselves. The neighbor sieve excludes their
contacts, so the remaining odd reserve is a genuine independent cube. -/
theorem xing_short_forbidden_protection (a M Y J n:ℕ)
    (ha:0<a) (hY0:0<Y) (hn:0<n) (hd:n∣xingOddLCM Y)
    (hcontact:∀ p e j:ℕ,p.Prime→0<e→p^e≤M→0<j→j≤J→n-1≠j*p^e∧n+1≠j*p^e):
    n∉xingShortForbidden a M Y J ∧ n-1∉xingShortForbidden a M Y J ∧ n+1∉xingShortForbidden a M Y J := by
  refine ⟨?_,?_,?_⟩
  · intro H
    obtain ⟨p,e,hp,he,hy,hm,hmax,hj,hjp,hlog,hdiv⟩:=(Finset.mem_filter.mp H).2
    have hQ:=xing_odd_lcm_pos Y
    have hval: e≤(xingOddLCM Y).factorization p:=(hp.pow_dvd_iff_le_factorization hQ.ne').mp (hdiv.trans hd)
    exact (not_le_of_gt hy) ((Nat.pow_le_pow_right hp.pos hval).trans (xing_odd_lcm_power_bound Y p hp hY0))
  · intro H
    obtain ⟨p,e,hp,he,hy,hm,hmax,hj,hjp,hlog,j,hj'⟩:=(Finset.mem_filter.mp H).2
    have hpos:0<n-1:=ha.trans_le (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).1
    have hj0:0<j:=by
      by_contra! H
      have heq:j=0:=by omega
      simp [heq] at hj'
      omega
    have hjM:j≤M/p^e:=(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rw [Nat.mul_comm,←hj'];exact (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).2)
    exact (hcontact p e j hp he hm hj0 (hjM.trans hj)).1 (by simpa [Nat.mul_comm] using hj')
  · intro H
    obtain ⟨p,e,hp,he,hy,hm,hmax,hj,hjp,hlog,j,hj'⟩:=(Finset.mem_filter.mp H).2
    have hj0:0<j:=by
      by_contra! H
      have heq:j=0:=by omega
      simp [heq] at hj'
    have hjM:j≤M/p^e:=(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rw [Nat.mul_comm,←hj'];exact (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).2)
    exact (hcontact p e j hp he hm hj0 (hjM.trans hj)).2 (by simpa [Nat.mul_comm] using hj')

#print axioms xing_short_forbidden_disjoint
#print axioms xing_short_forbidden_protection
end
end Erdos287
