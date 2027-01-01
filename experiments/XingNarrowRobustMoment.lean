import XingMomentGapDecode
namespace Erdos287
open scoped BigOperators
/-- Recover all offset moments through degree m even when reciprocal
sums differ slightly, provided the precision survives multiplication
by L at each step. -/
theorem xing_narrow_robust_moments (S T:Finset ℤ) (L W R m:ℕ) (ε:ℚ)
    (hL:0<L) (hε:0≤ε)
    (hS:∀ x∈S,0≤x∧x≤(W:ℤ)) (hT:∀ x∈T,0≤x∧x≤(W:ℤ))
    (hSc:S.card≤R) (hTc:T.card≤R)
    (he:|(∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x))|≤ε)
    (hsize:∀ j≤m,(L:ℚ)^(j+1)*ε+(R:ℚ)*W^(j+1)/L<1) :
    ∀ j≤m,(∑ x∈S,x^j)=(∑ x∈T,x^j) := by
  let F:=fun (A:Finset ℤ) (j:ℕ)=>∑ x∈A,(x:ℚ)^j/((L:ℚ)+(x:ℚ))
  let P:=fun (A:Finset ℤ) (j:ℕ)=>∑ x∈A,x^j
  have hLq:(0:ℚ)<L:=by exact_mod_cast hL
  have hrec (A:Finset ℤ) (j:ℕ) (hA:∀ x∈A,0≤x∧x≤(W:ℤ)):
      (L:ℚ)*F A j=((P A j:ℤ):ℚ)-F A (j+1):=by
    dsimp [F,P]
    push_cast
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have hx0:(0:ℚ)≤x:=by exact_mod_cast (hA x hx).1
    have hden:((L:ℚ)+(x:ℚ))≠0:=by positivity
    rw [pow_succ]
    field_simp
    ring
  have bound (A:Finset ℤ) (j:ℕ) (hA:∀ x∈A,0≤x∧x≤(W:ℤ)) (hc:A.card≤R):
      0≤F A j∧F A j≤(R:ℚ)*W^j/L:=by
    constructor
    · apply Finset.sum_nonneg
      intro x hx
      have hx0:(0:ℚ)≤x:=by exact_mod_cast (hA x hx).1
      positivity
    · calc
        _≤∑ _x∈A,(W:ℚ)^j/L:=by
          apply Finset.sum_le_sum
          intro x hx
          have hx0:(0:ℚ)≤x:=by exact_mod_cast (hA x hx).1
          have hxW:(x:ℚ)≤W:=by exact_mod_cast (hA x hx).2
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxW _) (by positivity) |>.trans
            (div_le_div_of_nonneg_left (by positivity) hLq (by linarith))
        _=(A.card:ℚ)*W^j/L:=by simp [div_eq_mul_inv,mul_assoc]
        _≤(R:ℚ)*W^j/L:=by
          apply div_le_div_of_nonneg_right _ hLq.le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have eq0:|F S 0-F T 0|≤ε:=by simpa [F] using he
  have step (j:ℕ) (hj:j≤m) (hF:|F S j-F T j|≤(L:ℚ)^j*ε):
      P S j=P T j∧|F S (j+1)-F T (j+1)|≤(L:ℚ)^(j+1)*ε:=by
    have hB:=max_le (bound S (j+1) hS hSc).2 (bound T (j+1) hT hTc).2
    have hh:=hsize j hj
    have hbd:(L:ℚ)*((L:ℚ)^j*ε)+max (F S (j+1)) (F T (j+1))<1:=by
      rw [←mul_assoc,←pow_succ']
      linarith
    have h:=xing_moment_gap_decode (P S j) (P T j) L (F S j) (F T j) (F S (j+1)) (F T (j+1)) ((L:ℚ)^j*ε)
      hL (by positivity) (hrec S j hS) (hrec T j hT) hF
      (bound S (j+1) hS hSc).1 (bound T (j+1) hT hTc).1 hbd
    exact ⟨h.1,by simpa [pow_succ',mul_assoc] using h.2⟩
  have hF:∀ j≤m+1,|F S j-F T j|≤(L:ℚ)^j*ε:=by
    intro j hj
    induction j with
    |zero=>simpa using eq0
    |succ j ih=>exact (step j (by omega) (ih (by omega))).2
  intro j hj
  exact (step j hj (hF j (by omega))).1
#print axioms xing_narrow_robust_moments
end Erdos287
