import XingNarrowExchangeTwoFrozen
import MomentNewtonReconstruction
open scoped BigOperators
namespace Erdos287
/-- Extract ordinary integral offset moments one at a time from
equality of reciprocal masses. No geometric-series approximation
is needed: the next weighted reciprocal moment is the exact error. -/
theorem xing_narrow_moment_transfer (S T:Finset ℤ) (L W R:ℕ)
    (hL:0<L) (hS:∀ x∈S,0≤x∧x≤(W:ℤ)) (hT:∀ x∈T,0≤x∧x≤(W:ℤ))
    (hSc:S.card≤R) (hTc:T.card≤R)
    (he:∑ x∈S,(1:ℚ)/(L+x)=∑ x∈T,(1:ℚ)/(L+x))
    (m:ℕ) (hsize:∀ j≤m,R*W^(j+1)<L) :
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
  have eq0:F S 0=F T 0:=by simpa [F] using he
  have step (j:ℕ) (hj:j≤m) (hF:F S j=F T j):
      P S j=P T j∧F S (j+1)=F T (j+1):=by
    have hrS:=hrec S j hS
    have hrT:=hrec T j hT
    rw [hF] at hrS
    have hd:((P S j:ℤ):ℚ)-((P T j:ℤ):ℚ)=F S (j+1)-F T (j+1):=by linarith
    have hbS:=bound S (j+1) hS hSc
    have hbT:=bound T (j+1) hT hTc
    have hb:(R:ℚ)*W^(j+1)/L<1:=(div_lt_iff₀ hLq).mpr (by
      rw [one_mul]
      exact_mod_cast hsize j hj)
    have hP:P S j=P T j:=by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · have h':((P S j:ℤ):ℚ)+1≤((P T j:ℤ):ℚ):=by exact_mod_cast (show P S j+1≤P T j by omega)
        linarith [hbS.1,hbT.2]
      · have h':((P T j:ℤ):ℚ)+1≤((P S j:ℤ):ℚ):=by exact_mod_cast (show P T j+1≤P S j by omega)
        linarith [hbT.1,hbS.2]
    refine ⟨hP,?_⟩
    rw [hP,sub_self] at hd
    linarith
  have hF:∀ j≤m+1,F S j=F T j:=by
    intro j hj
    induction j with
    |zero=>exact eq0
    |succ j ih=>exact (step j (by omega) (ih (by omega))).2
  intro j hj
  exact (step j hj (hF j (by omega))).1
#print axioms xing_narrow_moment_transfer
end Erdos287
