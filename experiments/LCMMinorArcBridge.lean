import ProtectedDigitFiberBudget
open scoped BigOperators
namespace Erdos287
/-- The determinant-one cofactor parametrization does not require
a bound on the slope. If m divides a neighbor, the residue class
is unique and the second affine form is integral. -/
theorem neighbor_affine_param (A m u t P s:ℤ)
    (hm:m≠0) (hs:s=1∨s= -1)
    (he:A*(u+m*t)+s=m*P) :
    ∃ b:ℤ,m*b=A*u+s ∧ P=A*t+b ∧
      ∀ z:ℤ,IsCoprime (m*z+u) (A*z+b) := by
  let b:=P-A*t
  have hb:m*b=A*u+s:=by dsimp [b];linear_combination -he
  refine ⟨b,hb,by simp [b],neighbor_two_form_determinant A m u b s hs hb⟩
/-- If a common integer lies within a short interval for each carrier
of a base, the base spacing forces all witnesses to coincide. This
is the finite LCM step in Croot's minor arc argument. -/
theorem common_base_short_window {I:Type*} [Nonempty I]
    (n l r:ℕ) (f:I→ℕ) (hn:0<n) (hwidth:r-l<n)
    (hf:∀ i,l≤f i∧f i≤r∧n∣f i):
    ∃ v,∀ i,f i=v := by
  obtain ⟨i⟩:=‹Nonempty I›
  refine ⟨f i,?_⟩
  intro j
  obtain ⟨hl,hr,⟨u,hu⟩⟩:=hf i
  obtain ⟨hl',hr',⟨v,hv⟩⟩:=hf j
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hvu:v<u:=by
      by_contra! hh
      have :=Nat.mul_le_mul_left n hh
      omega
    have hmul:=Nat.mul_le_mul_left n (show v+1≤u by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    omega
  · have huv:u<v:=by
      by_contra! hh
      have :=Nat.mul_le_mul_left n hh
      omega
    have hmul:=Nat.mul_le_mul_left n (show u+1≤v by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    omega
/-- If the entire preserved LCM does not divide any integer in the
window, every base family supplies at least one nondividing carrier. -/
theorem lcm_family_nondividing (C:Finset ℕ) (n Q l r:ℕ)
    (hn:0<n) (hwidth:r-l<n) (hC:C.Nonempty)
    (hb:∀ d∈C,n∣d) (hQ:Q∣C.lcm id)
    (hno:∀ v,l≤v→v≤r→¬Q∣v):
    ∃ d∈C,∀ v,l≤v→v≤r→¬d∣v := by
  classical
  by_contra! hh
  have hex:∀ d:↥C,∃ v,l≤v∧v≤r∧d.val∣v:=by
    intro d
    obtain ⟨v,h1,h2,h3⟩:=hh d.val d.property
    exact ⟨v,h1,h2,h3⟩
  choose f hf using hex
  letI : Nonempty ↥C:=⟨⟨hC.choose,hC.choose_spec⟩⟩
  obtain ⟨v,hv⟩:=common_base_short_window n l r f hn hwidth (fun d=>⟨(hf d).1,(hf d).2.1,(hb _ d.property).trans (hf d).2.2⟩)
  have hdiv:C.lcm id∣v:=by
    apply Finset.lcm_dvd
    intro d hd
    rw [←hv ⟨d,hd⟩]
    exact (hf ⟨d,hd⟩).2.2
  have h0:=hf ⟨hC.choose,hC.choose_spec⟩
  rw [hv] at h0
  exact hno v h0.1 h0.2.1 (hQ.trans hdiv)
#print axioms neighbor_affine_param
#print axioms common_base_short_window
#print axioms lcm_family_nondividing
end Erdos287

