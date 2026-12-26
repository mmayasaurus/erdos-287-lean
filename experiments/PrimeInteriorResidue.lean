import PowerLayerNormalization
open scoped BigOperators
namespace Erdos287

/-- Every nonzero residue occurs in an interior period, including
at an arbitrary offset of the original interval. -/
theorem interior_residue_multiple (a M Q p r:ℕ) (hQ:0<Q) (hp:0<p)
    (hr:0<r ∧ r<p) (hwide:a+Q*p<M) :
    ∃ c:ℕ,0<c ∧ c%p=r ∧ a<Q*c ∧ Q*c<M := by
  let k:=a/Q+1
  let c:=k+(r+p-k%p)%p
  have hk:0<k:=by simp [k]
  have hrem:(r+p-k%p)%p<p:=Nat.mod_lt _ hp
  have hkc:k≤c:=by dsimp [c];omega
  have hcu:c<k+p:=by dsimp [c];omega
  have hmod:c%p=r:=by
    have hm:=Nat.mod_lt k hp
    have hv:k%p+(r+p-k%p)=r+p:=by omega
    dsimp [c]
    have h1:(k+(r+p-k%p)%p)%p=(k%p+(r+p-k%p)%p)%p:=by
      simpa only [Nat.mod_mod] using (Nat.add_mod k ((r+p-k%p)%p) p)
    have h2:(k%p+(r+p-k%p))%p=(k%p+(r+p-k%p)%p)%p:=by
      simpa only [Nat.mod_mod] using (Nat.add_mod (k%p) (r+p-k%p) p)
    change (k+(r+p-k%p)%p)%p=r
    rw [h1,←h2,hv,Nat.add_mod_right,Nat.mod_eq_of_lt hr.2]
  have hl:a<Q*k:=by
    have h:=Nat.div_add_mod a Q
    have hr:=Nat.mod_lt a hQ
    dsimp [k]
    rw [Nat.mul_add,mul_one]
    omega
  have hu:Q*c≤a+Q*p:=by
    have hc:c≤a/Q+p:=by dsimp [k] at hcu;omega
    have he:=Nat.mul_le_mul_left Q hc
    have hdiv:Q*(a/Q)≤a:=by simpa [Nat.mul_comm] using Nat.div_mul_le_self a Q
    calc
      Q*c≤Q*(a/Q+p):=he
      _=Q*(a/Q)+Q*p:=Nat.mul_add _ _ _
      _≤a+Q*p:=Nat.add_le_add_right hdiv _
  exact ⟨c,by omega,hmod,hl.trans_le (Nat.mul_le_mul_left Q hkc),hu.trans_lt hwide⟩

/-- Unlike the highest two layers, lower p-adic layers always
have an interior representative of each nonzero residue in
a span M>2a for p≥2. -/
theorem lower_prime_layer_residue (a M p j r:ℕ) (hp:p.Prime)
    (hwide:2*a<M) (hj:j+2≤Nat.log p M) (hr:0<r ∧ r<p) :
    ∃ c:ℕ,0<c ∧ c%p=r ∧ a<p^j*c ∧ p^j*c<M := by
  have hM:0<M:=by omega
  have he:p^Nat.log p M≤M:=Nat.pow_log_le_self p hM.ne'
  have hpow:p^(j+2)≤p^Nat.log p M:=Nat.pow_le_pow_right hp.pos hj
  rw [pow_succ,pow_succ] at hpow
  have hp2:=Nat.mul_le_mul_left (p^j*p) hp.two_le
  apply interior_residue_multiple a M (p^j) p r (pow_pos hp.pos _) hp.pos hr
  omega
#print axioms interior_residue_multiple
#print axioms lower_prime_layer_residue
end Erdos287
