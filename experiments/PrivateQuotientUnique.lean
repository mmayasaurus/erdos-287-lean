import PrivateDifferenceDigit
import Mathlib.Data.Int.GCD
open scoped BigOperators
namespace Erdos287
/-- An invertible coefficient gives a unique residue for a row quotient. -/
theorem private_quotient_congruent (Q g T k l:ℤ)
    (hcop:IsCoprime Q g) (hk:Q∣T-g*k) (hl:Q∣T-g*l):Q∣k-l:=by
  have hd:=dvd_sub hl hk
  have he:(T-g*l)-(T-g*k)=g*(k-l):=by ring
  rw [he] at hd
  obtain ⟨a,b,hab⟩:=hcop
  have h1:Q∣a*Q*(k-l):=by
    exact ⟨a*(k-l),by ring⟩
  have h2:Q∣b*(g*(k-l)):=dvd_mul_of_dvd_right hd b
  have h3:=dvd_add h1 h2
  have hh:a*Q*(k-l)+b*(g*(k-l))=k-l:=by
    calc
      _=(a*Q+b*g)*(k-l):=by ring
      _=_:=by rw [hab,one_mul]
  rwa [hh] at h3
/-- A narrow integer interval admits at most one normalized quotient
with the required private modular digit. -/
theorem private_quotient_unique (Q g T u v k l:ℤ)
    (hQ:0<Q) (hcop:IsCoprime Q g) (hwidth:v-u<Q)
    (hk:u≤k∧k≤v) (hl:u≤l∧l≤v)
    (hkr:Q∣T-g*k) (hlr:Q∣T-g*l):k=l:=by
  obtain ⟨c,hc⟩:=private_quotient_congruent Q g T k l hcop hkr hlr
  by_contra hn
  have hcne:c≠0:=by intro he;rw [he,mul_zero] at hc;omega
  rcases lt_or_gt_of_ne hcne with h|h
  · have h1:c≤-1:=by omega
    nlinarith [mul_le_mul_of_nonneg_left h1 hQ.le]
  · have h1:1≤c:=by omega
    nlinarith [mul_le_mul_of_nonneg_left h1 hQ.le]
#print axioms private_quotient_congruent
#print axioms private_quotient_unique
end Erdos287

