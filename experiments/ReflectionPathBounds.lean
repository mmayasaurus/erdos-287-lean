import ReflectionCRTFixture
open scoped BigOperators
namespace Erdos287
/-- The two-step reflection identity bounds neighboring center
separation by the diameter of the actual carrier interval and
the two contact errors. -/
theorem reflection_two_step_bound (a M x y z Q R δ ε w:ℤ)
    (hX:a≤x∧x≤M) (hZ:a≤z∧z≤M)
    (h1:y=Q-x+δ) (h2:z=R-y+ε)
    (hδ:|δ|≤w) (hε:|ε|≤w):
    |R-Q|≤M-a+2*w:=by
  rw [abs_le] at hδ hε ⊢
  constructor <;> linarith

theorem reflection_four_step_exact (x₁ x₂ x₃ x₄ Q₁ Q₂ Q₃ Q₄ δ₁ δ₂ δ₃ δ₄:ℤ)
    (h1:x₂=Q₁-x₁+δ₁) (h2:x₃=Q₂-x₂+δ₂)
    (h3:x₄=Q₃-x₃+δ₃) (h4:x₁=Q₄-x₄+δ₄) :
    Q₁+Q₃-(Q₂+Q₄)=δ₂+δ₄-(δ₁+δ₃):=by linarith

/-- Four adjacent reflections in ordinary primes >3 force
equal alternating prime-square sums and balanced contact signs. -/
theorem ordinary_four_reflection_exact (p q r s:ℕ)
    (x₁ x₂ x₃ x₄ δ₁ δ₂ δ₃ δ₄:ℤ)
    (hp:p.Prime∧3<p) (hq:q.Prime∧3<q)
    (hr:r.Prime∧3<r) (hs:s.Prime∧3<s)
    (h1:x₂=(p:ℤ)^2-x₁+δ₁) (h2:x₃=(q:ℤ)^2-x₂+δ₂)
    (h3:x₄=(r:ℤ)^2-x₃+δ₃) (h4:x₁=(s:ℤ)^2-x₄+δ₄)
    (hδ₁:|δ₁|≤1) (hδ₂:|δ₂|≤1) (hδ₃:|δ₃|≤1) (hδ₄:|δ₄|≤1):
    p^2+r^2=q^2+s^2 ∧ δ₁+δ₃=δ₂+δ₄:=by
  have h:=reflection_four_step_exact x₁ x₂ x₃ x₄ ((p:ℤ)^2) ((q:ℤ)^2) ((r:ℤ)^2) ((s:ℤ)^2)
    δ₁ δ₂ δ₃ δ₄ h1 h2 h3 h4
  have hp':(p:ℤ)^2%24=1:=by exact_mod_cast prime_square_mod24 p hp.1 hp.2
  have hq':(q:ℤ)^2%24=1:=by exact_mod_cast prime_square_mod24 q hq.1 hq.2
  have hr':(r:ℤ)^2%24=1:=by exact_mod_cast prime_square_mod24 r hr.1 hr.2
  have hs':(s:ℤ)^2%24=1:=by exact_mod_cast prime_square_mod24 s hs.1 hs.2
  rw [abs_le] at hδ₁ hδ₂ hδ₃ hδ₄
  have he:δ₁+δ₃=δ₂+δ₄:=by omega
  have hqeq:(p:ℤ)^2+(r:ℤ)^2=(q:ℤ)^2+(s:ℤ)^2:=by linarith
  exact ⟨by exact_mod_cast hqeq,he⟩
#print axioms reflection_two_step_bound
#print axioms reflection_four_step_exact
#print axioms ordinary_four_reflection_exact
end Erdos287
