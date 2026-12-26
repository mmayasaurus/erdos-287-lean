import JointSieveError
open scoped BigOperators
namespace Erdos287

/-- Distinct integer moduli at least two have coprime-density product
at least 1/(r+1). No analytic prime-distribution assumption is needed. -/
theorem distinct_moduli_density (Q:Finset ℕ) (hQ:∀ q∈Q,2≤q) :
    (1:ℚ)/(Q.card+1:ℕ)≤∏ q∈Q,(1-(1:ℚ)/q) := by
  classical
  induction Q using Finset.induction_on_max with
  | empty => simp
  | insert q T hlt ih =>
    have hqn:q∉T:=fun h=>Nat.lt_irrefl _ (hlt q h)
    have hq:2≤q:=hQ q (Finset.mem_insert_self _ _)
    have hT:∀ t∈T,2≤t:=fun t ht=>hQ t (Finset.mem_insert_of_mem ht)
    have hsub:T⊆Finset.Icc 2 (q-1):=by
      intro t ht
      exact Finset.mem_Icc.mpr ⟨hT t ht,by have :=hlt t ht;omega⟩
    have hb:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hb
    have hqc:T.card+2≤q:=by omega
    have hi:=ih hT
    rw [Finset.card_insert_of_notMem hqn,Finset.prod_insert hqn]
    have hqpos:0<(q:ℚ):=by exact_mod_cast (show 0<q by omega)
    have hrpos:0<((T.card+2:ℕ):ℚ):=by positivity
    have hle:(1:ℚ)/q≤1/(T.card+2:ℕ):=one_div_le_one_div_of_le hrpos (by exact_mod_cast hqc)
    have hnon:0≤1-(1:ℚ)/q:=by
      have hh: (1:ℚ)/q≤1:=by apply (div_le_iff₀ hqpos).mpr; rw [one_mul]; exact_mod_cast (show 1≤q by omega)
      linarith
    calc
      (1:ℚ)/(T.card+1+1:ℕ)=(1-1/(T.card+2:ℕ))*(1/(T.card+1:ℕ)) := by push_cast; field_simp; ring
      _≤(1-(1:ℚ)/q)*(1/(T.card+1:ℕ)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _≤(1-(1:ℚ)/q)*∏ t∈T,(1-(1:ℚ)/t):=mul_le_mul_of_nonneg_left hi hnon
#print axioms distinct_moduli_density
end Erdos287
