import ChangedRowDegreeBound
import SparseCofactorNeutral
open scoped BigOperators
namespace Erdos287

/-- The total row support is bounded by contact degree plus isolated
    changed-site count. -/
theorem row_degree_plus_isolated (X:Finset ℕ) (label:ℕ→ℕ)
    (p M:ℕ) (N:Finset ℕ) (f:ℕ→ℕ)
    (hX:∀ n∈X,0<n ∧ n≤M ∧ label n∣n)
    (hN:∀ n∈X,label n=p→(∃ v∈X,n+1=v∨v+1=n)→
      f n∈X ∧ (n+1=f n∨f n+1=n) ∧ label (f n)∈N)
    (hc:∀ q∈N,Nat.Coprime p q ∧ 2*M<p*q)
    (hPN:p∉N) :
    (X.filter (fun n=>label n=p)).card≤N.card+
      ((X.filter (fun n=>label n=p)).filter
        (fun n=>¬∃ v∈X,n+1=v∨v+1=n)).card := by
  classical
  have hh:=changed_row_degree_bound X label p M N f hX hN hc hPN
  have he:=
    (X.filter (fun n=>label n=p)).card_filter_add_card_filter_not
      (fun n=>∃ v∈X,n+1=v∨v+1=n)
  omega

/-- Small row support via a geometry degree bound forces mass
    neutrality whenever the exact sparse numerator inequality
    holds. This is an explicit necessary condition for a nonzero move. -/
theorem sparse_row_degree_neutral (X:Finset ℕ) (label:ℕ→ℕ)
    (p M K:ℕ) (N:Finset ℕ) (f:ℕ→ℕ) (C:Finset ℕ) (sgn:ℕ→ℤ)
    (hp:0<p) (hK:0<K)
    (hX:∀ n∈X,0<n ∧ n≤M ∧ label n∣n)
    (hN:∀ n∈X,label n=p→(∃ v∈X,n+1=v∨v+1=n)→
      f n∈X ∧ (n+1=f n∨f n+1=n) ∧ label (f n)∈N)
    (hc:∀ q∈N,Nat.Coprime p q ∧ 2*M<p*q)
    (hPN:p∉N)
    (hC:∀ c∈C,0<c ∧ c≤K) (hs:∀ c∈C,|sgn c|≤1)
    (hmap:C.card=(X.filter (fun n=>label n=p)).card)
    (hdiv:(p:ℤ)∣∑ c∈C,sgn c*((∏ d∈C,d)/c:ℕ))
    (hsmall:let D:=N.card+((X.filter (fun n=>label n=p)).filter
        (fun n=>¬∃ v∈X,n+1=v∨v+1=n)).card
      D*K^(D-1)<p) :
    (∑ c∈C,(sgn c:ℚ)/(p*c:ℕ))=0 := by
  classical
  let D:=N.card+((X.filter (fun n=>label n=p)).filter
        (fun n=>¬∃ v∈X,n+1=v∨v+1=n)).card
  have hd : C.card≤D := by
    rw [hmap]
    exact row_degree_plus_isolated X label p M N f hX hN hc hPN
  have hpow : K^(C.card-1)≤K^(D-1) :=
    Nat.pow_le_pow_right hK (Nat.sub_le_sub_right hd 1)
  have hmul := Nat.mul_le_mul hd hpow
  exact sparse_cofactor_mass_neutral C K p sgn hp hC hs hdiv (hmul.trans_lt hsmall)

#print axioms row_degree_plus_isolated
#print axioms sparse_row_degree_neutral
end Erdos287
