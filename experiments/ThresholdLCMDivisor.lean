import ProtectedLCMDigit
open scoped BigOperators
namespace Erdos287
/-- The high congruence at cutoff B is the quotient of the two
universal LCMs. Its valuation records exactly the layers above B. -/
theorem threshold_lcm_divisor_val (M B p:ℕ) (hB:B≤M) (hp:p.Prime):
    (Nat.lcmUpto M/Nat.lcmUpto B).factorization p=Nat.log p M-Nat.log p B := by
  have hdiv:=Nat.lcmUpto_dvd_lcmUpto hB
  have hw:0<Nat.lcmUpto M/Nat.lcmUpto B:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hdiv) (Nat.lcmUpto_pos B)
  have hh:=congrArg (fun d:ℕ=>d.factorization p) (Nat.div_mul_cancel hdiv)
  rw [Nat.factorization_mul hw.ne' (Nat.lcmUpto_ne_zero B),Finsupp.add_apply,
      Nat.factorization_lcmUpto B hp,Nat.factorization_lcmUpto M hp] at hh
  omega

theorem threshold_lcm_divisor_pos (M B:ℕ) (hB:B≤M):
    0<Nat.lcmUpto M/Nat.lcmUpto B:=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) (Nat.lcmUpto_dvd_lcmUpto hB)) (Nat.lcmUpto_pos B)

/-- Every site whose maximal prime powers are at most the cutoff
preserves the initial high congruence automatically. -/
theorem threshold_lcm_preserved (M B d:ℕ) (hB:B≤M) (hd:0<d∧d≤M)
    (hs:∀ p:ℕ,p.Prime→p^(d.factorization p)≤B):
    Nat.lcmUpto M/Nat.lcmUpto B∣Nat.lcmUpto M/d := by
  have hdiv:d∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hd)
  have hw:0<Nat.lcmUpto M/d:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hdiv) hd.1
  apply (Nat.factorization_le_iff_dvd (threshold_lcm_divisor_pos M B hB).ne' hw.ne').1
  intro p
  by_cases hp:p.Prime
  · rw [threshold_lcm_divisor_val M B p hB hp]
    have hv:=protected_lcm_weight_val M p d hp hd
    have hl:d.factorization p≤Nat.log p B:=Nat.le_log_of_pow_le hp.one_lt (hs p hp)
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- An inactive first digit at the upper cutoff is automatically
already cleared by the initial divisor. -/
theorem threshold_prefix_automatic (M B p j:ℕ) (hB:B≤M) (hp:p.Prime)
    (hj:0<j) (hpow:p^j≤B) (hnext:B<p^(j+1)):
    p^(Nat.log p M-j)∣Nat.lcmUpto M/Nat.lcmUpto B := by
  have he:Nat.log p B=j:=Nat.log_eq_of_pow_le_of_lt_pow hpow hnext
  apply (hp.pow_dvd_iff_le_factorization (threshold_lcm_divisor_pos M B hB).ne').mpr
  rw [threshold_lcm_divisor_val M B p hB hp,he]

/-- Every hole outside the active high support is irrelevant to the
high congruence. Conversely, each active hole has a short cofactor
if the chosen cutoff controls M/B. -/
theorem threshold_active_short (M B d K:ℕ) (hB:B≤M) (hd:0<d∧d≤M)
    (hK:M≤K*B)
    (hactive:¬Nat.lcmUpto M/Nat.lcmUpto B∣Nat.lcmUpto M/d):
    ∃ m j r:ℕ,1≤m∧m≤K∧0<j∧r.Prime∧r^j≤M∧d=m*r^j := by
  have hsmall:0<B:=by
    have hM0:=hd.1.trans_le hd.2
    by_contra! h
    have he:B=0:=by omega
    rw [he,mul_zero] at hK
    omega
  have h:=mt (threshold_lcm_preserved M B d hB hd) hactive
  push_neg at h
  obtain ⟨r,hr,hrB⟩:=h
  let j:=d.factorization r
  have hrj:0<j:=by
    by_contra! hz
    have he:j=0:=by omega
    change B<r^j at hrB
    rw [he,pow_zero] at hrB
    omega
  have hz:r^j∣d:=(hr.pow_dvd_iff_le_factorization hd.1.ne').mpr le_rfl
  let m:=d/r^j
  have hm:m*r^j=d:=Nat.div_mul_cancel hz
  have hm0:0<m:=Nat.div_pos (Nat.le_of_dvd hd.1 hz) (pow_pos hr.pos _)
  have hmK:m≤K:=by
    by_contra! hgt
    have h1:=Nat.mul_le_mul (show K+1≤m by omega) (show B≤r^j from hrB.le)
    have h2:(K+1)*B>K*B:=by nlinarith
    rw [hm] at h1
    omega
  exact ⟨m,j,r,hm0,hmK,hrj,hr,(Nat.le_of_dvd hd.1 hz).trans hd.2,hm.symm⟩

#print axioms threshold_lcm_divisor_val
#print axioms threshold_lcm_preserved
#print axioms threshold_prefix_automatic
#print axioms threshold_active_short
end Erdos287
