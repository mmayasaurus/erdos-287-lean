module
public import Mathlib.Tactic
public import TriadicCarryFixture
@[expose] public section
namespace Erdos287

/-- A simple compatible ternary mask that keeps all odd sites and
omits only the even carrier 4h among sites inside (h,6h]. -/
theorem ternary_even_omission_mask :
    (60*0+30*1+20*1+15*0+12*1+10*1 : ℕ)%9=0 := by decide

/-- At any even modulus Q>4, the prescribed four retained carriers
cannot be multiples of Q when Q is a power of two and h is odd.
Use explicit 4|Q to avoid any logarithmic hypotheses. -/
theorem ternary_dyadic_anchors (h Q : ℕ)
    (hh : h%2=1) (hQ : 4∣Q) :
    ¬ Q∣2*h ∧ ¬ Q∣3*h ∧ ¬ Q∣5*h ∧ ¬ Q∣6*h := by
  constructor
  · intro H
    have H' := dvd_trans hQ H
    omega
  constructor
  · intro H
    have H' := dvd_trans hQ H
    omega
  constructor
  · intro H
    have H' := dvd_trans hQ H
    omega
  · intro H
    have H' := dvd_trans hQ H
    omega

/-- Any pattern that omits only even integers is gap-two compatible
on its interval; this covers arbitrary deletions of top dyadic rows
and the omitted fourth ternary carrier. -/
theorem even_omissions_no_adjacent (S : ℕ → Bool)
    (h : ∀ n, n%2=1 → S n=true) :
    ∀ n, S n=true ∨ S (n+1)=true := by
  intro n
  by_cases hn : n%2=1
  · exact Or.inl (h n hn)
  · exact Or.inr (h (n+1) (by omega))

/-- Joint membership pattern respecting both fixed-depth masks. -/
def ternaryDyadicSelect (h Q n : ℕ) : Bool :=
  decide (n≠4*h ∧ ¬ Q∣n)

theorem ternary_dyadic_select (h Q : ℕ)
    (hh : 0<h) (ho : h%2=1) (hQ : 4∣Q) :
    ternaryDyadicSelect h Q (2*h)=true ∧
    ternaryDyadicSelect h Q (3*h)=true ∧
    ternaryDyadicSelect h Q (4*h)=false ∧
    ternaryDyadicSelect h Q (5*h)=true ∧
    ternaryDyadicSelect h Q (6*h)=true ∧
    (∀ n, ternaryDyadicSelect h Q n=true ∨ ternaryDyadicSelect h Q (n+1)=true) := by
  obtain ⟨h2,h3,h5,h6⟩ := ternary_dyadic_anchors h Q ho hQ
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [ternaryDyadicSelect,h2]; omega
  · simp [ternaryDyadicSelect,h3]; omega
  · simp [ternaryDyadicSelect]
  · simp [ternaryDyadicSelect,h5]; omega
  · simp [ternaryDyadicSelect,h6]; omega
  · apply even_omissions_no_adjacent
    intro n hn
    simp [ternaryDyadicSelect]
    constructor
    · omega
    · intro hd
      have := dvd_trans hQ hd
      omega
/-- Fixed-depth high-row supports cannot overlap once their coprime
thresholds have product greater than the endpoint. -/
theorem coprime_high_rows_disjoint (P Q M d : ℕ)
    (hc : P.Coprime Q) (hp : 0<d) (hb : d≤M)
    (hprod : M<P*Q) : ¬ (P∣d ∧ Q∣d) := by
  rintro ⟨hP,hQ⟩
  have hh := hc.mul_dvd_of_dvd_of_dvd hP hQ
  have := Nat.le_of_dvd hp hh
  omega
#print axioms coprime_high_rows_disjoint
#print axioms ternary_even_omission_mask
#print axioms ternary_dyadic_anchors
#print axioms even_omissions_no_adjacent
#print axioms ternary_dyadic_select
end Erdos287
