import ProtectedLCMDigit
open scoped BigOperators
namespace Erdos287
/-- A pair with strictly smaller maximum prime power than a previously
processed digit cannot change that digit, even for different prime bases. -/
theorem lower_pair_preserves_higher_digit (M p j u v Q:ℕ)
    (hp:p.Prime) (hj:0<j) (hjlog:j≤Nat.log p M)
    (hu:0<u∧u≤M) (hv:0<v∧v≤M)
    (hQu:p^(u.factorization p)≤Q) (hQv:p^(v.factorization p)≤Q)
    (hQ:Q<p^j):
    ((p^(Nat.log p M-j+1):ℕ):ℤ)∣
      ((Nat.lcmUpto M/u:ℕ):ℤ)-(Nat.lcmUpto M/v:ℕ) := by
  have hval (x:ℕ) (hx:p^(x.factorization p)≤Q):x.factorization p≤j-1:=by
    by_contra! hh
    have h:j≤x.factorization p:=by omega
    exact (not_le_of_gt hQ) ((Nat.pow_le_pow_right hp.pos h).trans hx)
  have h1:=protected_lcm_weight_dvd M p u (j-1) hp hu (hval u hQu)
  have h2:=protected_lcm_weight_dvd M p v (j-1) hp hv (hval v hQv)
  have he:Nat.log p M-(j-1)=Nat.log p M-j+1:=by omega
  rw [he] at h1 h2
  exact dvd_sub (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Equal-base and different-base rows are both triangular when
their active prime powers are ordered in strictly decreasing order. -/
theorem isolated_layer_pair_triangular (M p j u v q k:ℕ)
    (hp:p.Prime) (hj:0<j) (hjlog:j≤Nat.log p M)
    (hq:q.Prime) (hu:0<u∧u≤M) (hv:0<v∧v≤M)
    (hact:u.factorization q=k)
    (hrest:∀ l:ℕ,l.Prime → l ≠ q → l^(u.factorization l)<q^k)
    (hpart:∀ l:ℕ,l.Prime→l^(v.factorization l)<q^k)
    (hQ:q^k<p^j):
    ((p^(Nat.log p M-j+1):ℕ):ℤ)∣
      ((Nat.lcmUpto M/u:ℕ):ℤ)-(Nat.lcmUpto M/v:ℕ) := by
  apply lower_pair_preserves_higher_digit M p j u v (q^k) hp hj hjlog hu hv _ (hpart p hp).le hQ
  by_cases h:p=q
  · subst p
    rw [hact]
  · exact (hrest p hp h).le
#print axioms lower_pair_preserves_higher_digit
#print axioms isolated_layer_pair_triangular
end Erdos287
