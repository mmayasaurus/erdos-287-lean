import RowQuotientParity
open scoped BigOperators
namespace Erdos287

/-- Clearing the cofactor row and dividing by its prime gives the
same exact contribution after moving to any common denominator. -/
theorem cleared_row_quotient_transfer (L D p q:ℕ) (S:Finset ℕ)
    (hD:0<D) (hp:0<p) (hdiv:p*D∣L)
    (hS:∀ c∈S,0<c ∧ c∣D)
    (hq:∑ c∈S,D/c=p*q) :
    ∑ c∈S,L/(p*c)=(L/D)*q := by
  obtain ⟨t,ht⟩:=hdiv
  have hterm:∀ c∈S,L/(p*c)=t*(D/c):=by
    intro c hc
    obtain ⟨hc0,hcD⟩:=hS c hc
    obtain ⟨u,hu⟩:=hcD
    rw [ht,hu]
    have hpc:0<p*c:=Nat.mul_pos hp hc0
    rw [show p*(c*u)*t=(p*c)*(t*u) by ring,Nat.mul_div_cancel_left _ hpc,
      Nat.mul_div_cancel_left _ hc0]
  rw [Finset.sum_congr rfl hterm,← Finset.mul_sum,hq,ht]
  rw [show p*D*t=D*(p*t) by ring,Nat.mul_div_cancel_left _ hD]
  ring

theorem cleared_row_quotient_mod (L D p m q₁ q₂:ℕ) (S T:Finset ℕ)
    (hD:0<D) (hp:0<p) (hdiv:p*D∣L)
    (hS:∀ c∈S,0<c ∧ c∣D) (hT:∀ c∈T,0<c ∧ c∣D)
    (hSsum:∑ c∈S,D/c=p*q₁) (hTsum:∑ c∈T,D/c=p*q₂)
    (hq:q₁≡q₂ [MOD m]) :
    (∑ c∈S,L/(p*c))≡(∑ c∈T,L/(p*c)) [MOD m] := by
  rw [cleared_row_quotient_transfer L D p q₁ S hD hp hdiv hS hSsum,
    cleared_row_quotient_transfer L D p q₂ T hD hp hdiv hT hTsum]
  exact Nat.ModEq.mul_left _ hq

def cofactorMask13A : Finset ℕ := {7,8,9,10,12}
def cofactorMask13B : Finset ℕ := {8,9,11,12}
theorem quotient13_fixture :
    (∑ c∈cofactorMask13A,27720/c)=13*1199 ∧
    (∑ c∈cofactorMask13B,27720/c)=13*875 ∧
    (1199:ℕ)≡875 [MOD 81] ∧
    cofactorMask13A.card≠cofactorMask13B.card := by decide
#print axioms cleared_row_quotient_transfer
#print axioms cleared_row_quotient_mod
#print axioms quotient13_fixture
end Erdos287
