import HighCoreSmallTopBudget
open scoped BigOperators
namespace Erdos287

/-- Cut off the very top layers at a row-dependent cofactor
threshold. Below it the available digit pool is large enough.
If the initial high layer is already short, keep it unchanged. -/
theorem high_row_small_cutoff (a M p h b:ℕ)
    (hp:p.Prime) (hh:1≤h) (he:h≤Nat.log p M+1)
    (hM:0<M) (ha:2*a<M) :
    ∃ t:ℕ,h≤t ∧ t≤Nat.log p M+1 ∧
      M≤(4*(p+b+1))*p^t ∧
      ∀ j,h≤j→j<t→a+p^j*(2*(p+b)+1)<M := by
  let D:=4*(p+b+1)
  have hD:1≤D:=by dsimp [D];omega
  have hex:∃ t:ℕ,h≤t ∧ M≤D*p^t:=by
    refine ⟨Nat.log p M+1,he,?_⟩
    have hh:=Nat.lt_pow_succ_log_self hp.one_lt M
    exact hh.le.trans (by simpa using Nat.mul_le_mul_right (p^(Nat.log p M+1)) hD)
  let t:=Nat.find hex
  have ht:=Nat.find_spec hex
  have hte:t≤Nat.log p M+1:=Nat.find_min' _ ⟨he,(Nat.lt_pow_succ_log_self hp.one_lt M).le.trans (by simpa using Nat.mul_le_mul_right (p^(Nat.log p M+1)) hD)⟩
  refine ⟨t,ht.1,hte,ht.2,?_⟩
  intro j hj hjt
  have hlt:D*p^j<M:=by
    by_contra! hbad
    exact Nat.find_min hex hjt ⟨hj,hbad⟩
  have h1:2*a<M:=ha
  have h2:2*(p^j*(2*(p+b)+1))≤D*p^j:=by
    dsimp [D]
    have hh:2*(2*(p+b)+1)≤4*(p+b+1):=by omega
    have hm:=Nat.mul_le_mul_right (p^j) hh
    convert hm using 1 <;> ring
  omega
#print axioms high_row_small_cutoff
end Erdos287
