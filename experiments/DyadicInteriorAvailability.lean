import MixedParityRepairActual
open scoped BigOperators
namespace Erdos287

/-- A full period of length 2Q suffices to find an interior site
with exact dyadic valuation, when Q is a power of two. -/
theorem interior_odd_multiple (a M Q:ℕ) (hQ:0<Q)
    (hwide:a+2*Q<M) :
    ∃ c:ℕ,0<c ∧ c%2=1 ∧ a<Q*c ∧ Q*c<M := by
  let k:=a/Q+1
  let c:=if k%2=1 then k else k+1
  have hk : 0<k:=by simp [k]
  have hcl:k≤c:=by dsimp [c]; split <;> omega
  have hcu:c≤k+1:=by dsimp [c];split <;> omega
  have hodd:c%2=1:=by dsimp [c];split <;> omega
  have hl:a<Q*k:=by
    have h:=Nat.div_add_mod a Q
    have hr:=Nat.mod_lt a hQ
    dsimp [k]
    rw [Nat.mul_add,mul_one]
    omega
  have hu:Q*(k+1)≤a+2*Q:=by
    have h:=Nat.mul_le_mul_left Q (show a/Q≤a/Q by rfl)
    have hd:Q*(a/Q)≤a:=by simpa [Nat.mul_comm] using Nat.div_mul_le_self a Q
    dsimp [k]
    rw [Nat.mul_add,Nat.mul_add]
    omega
  exact ⟨c,by omega,hodd,hl.trans_le (Nat.mul_le_mul_left Q hcl),
    (Nat.mul_le_mul_left Q hcu).trans_lt (hu.trans_lt hwide)⟩

/-- Every lower valuation layer (at least two below the top) is
available in a span longer than half the large endpoint.
The two highest layers are the only possible exceptions. -/
theorem lower_dyadic_layer_interior (a M j:ℕ) (hwide:2*a<M)
    (hj:j+2≤Nat.log 2 M) :
    ∃ c:ℕ,0<c ∧ c%2=1 ∧ a<2^j*c ∧ 2^j*c<M := by
  have hM:0<M:=by omega
  have he:2^(Nat.log 2 M)≤M:=Nat.pow_log_le_self 2 hM.ne'
  have hp:2^(j+2)≤2^(Nat.log 2 M):=Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ,pow_succ] at hp
  apply interior_odd_multiple a M (2^j) (by positivity)
  omega
#print axioms interior_odd_multiple
#print axioms lower_dyadic_layer_interior
end Erdos287
