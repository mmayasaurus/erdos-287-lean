module
public import ContactCycle
@[expose] public section
namespace Erdos287

/-- If each pair of coefficients contains exactly one number ≡2 mod4
and one odd number, their product parity valuation is exactly one. -/
def parityContact (v : ℤ × ℤ × ℤ) : Prop :=
  (v.1 % 2 = 1 ∧ v.2.1 % 4 = 2) ∨
  (v.1 % 4 = 2 ∧ v.2.1 % 2 = 1)

/-- Product parity counts for contact-chain coefficients. -/
def leftEvenCount : List (ℤ × ℤ × ℤ) → ℕ
  | [] => 0
  | v::L => (if v.1 % 2 = 0 then 1 else 0) + leftEvenCount L
def rightEvenCount : List (ℤ × ℤ × ℤ) → ℕ
  | [] => 0
  | v::L => (if v.2.1 % 2 = 0 then 1 else 0) + rightEvenCount L

theorem contact_parity_counts (L : List (ℤ × ℤ × ℤ))
    (h : ∀ v ∈ L, parityContact v) :
    leftEvenCount L + rightEvenCount L = L.length := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    have hh := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rcases h v (by simp) with h1 | h1
    · have ha : v.1 % 2 ≠ 0 := by omega
      have hb : v.2.1 % 2 = 0 := by omega
      simp [leftEvenCount,rightEvenCount,ha,hb]
      omega
    · have ha : v.1 % 2 = 0 := by omega
      have hb : v.2.1 % 2 ≠ 0 := by omega
      simp [leftEvenCount,rightEvenCount,ha,hb]
      omega

/-- Decompose both products into a power of two times odd integers. -/
theorem contact_parity_factors (L : List (ℤ × ℤ × ℤ))
    (h : ∀ v ∈ L, parityContact v) :
    ∃ A B : ℤ, A%2=1 ∧ B%2=1 ∧
      (contactChain L).1=2^leftEvenCount L*A ∧
      (contactChain L).2.1=2^rightEvenCount L*B := by
  induction L with
  | nil => exact ⟨1,1,by decide,by decide,by simp [contactChain,leftEvenCount],by simp [contactChain,rightEvenCount]⟩
  | cons v L ih =>
    rcases v with ⟨a,b,e⟩
    obtain ⟨A,B,hA,hB,h1,h2⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hh := h (a,b,e) (by simp)
    rcases hC : contactChain L with ⟨X,Y,E⟩
    simp [hC] at h1 h2
    simp only [parityContact] at hh
    rcases hh with hodd | hodd
    · have ha : a%2≠0 := by omega
      have hb : b%2=0 := by omega
      have hb' : (b/2)%2=1 := by omega
      have hb_eq : b=2*(b/2) := by omega
      refine ⟨a*A,(b/2)*B,by rw [Int.mul_emod,hodd.1,hA]; decide,
        by rw [Int.mul_emod,hb',hB]; decide,?_,?_⟩
      · simp [contactChain,hC,leftEvenCount,ha,h1]; ring
      · simp [contactChain,hC,rightEvenCount,hb,h2,pow_add]; (conv_lhs => rw [hb_eq]); ring
    · have ha : a%2=0 := by omega
      have hb : b%2≠0 := by omega
      have ha' : (a/2)%2=1 := by omega
      have ha_eq : a=2*(a/2) := by omega
      refine ⟨(a/2)*A,b*B,by rw [Int.mul_emod,ha',hA]; decide,
        by rw [Int.mul_emod,hodd.2,hB]; decide,?_,?_⟩
      · simp [contactChain,hC,leftEvenCount,ha,h1,pow_add]; (conv_lhs => rw [ha_eq]); ring
      · simp [contactChain,hC,rightEvenCount,hb,h2]; ring

/-- Odd multipliers cannot compensate distinct powers of two. -/
theorem odd_power_two_unique (m n : ℕ) (A B : ℤ)
    (hA : A%2=1) (hB : B%2=1) (he : 2^m*A=2^n*B) : m=n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [pow_zero,one_mul,pow_succ] at he
      have hh : A%2=0 := by rw [he]; ring_nf; simp [Int.mul_emod]
      omega
  | succ m ih =>
    cases n with
    | zero =>
      simp only [pow_zero,one_mul,pow_succ] at he
      have hh : B%2=0 := by rw [← he]; ring_nf; simp [Int.mul_emod]
      omega
    | succ n =>
      simp only [pow_succ] at he
      have he' : 2^m*A=2^n*B := by linarith
      rw [ih n he']

/-- In an odd cycle of contacts, some even coefficient must have
valuation at least two if the products balance. -/
theorem odd_contact_products_unbalanced (L : List (ℤ × ℤ × ℤ))
    (h : ∀ v ∈ L, parityContact v) (ho : L.length % 2 = 1) :
    (contactChain L).1 ≠ (contactChain L).2.1 := by
  intro he
  obtain ⟨A,B,hA,hB,h1,h2⟩ := contact_parity_factors L h
  rw [h1,h2] at he
  have hn := odd_power_two_unique _ _ A B hA hB he
  have hh := contact_parity_counts L h
  omega

theorem large_odd_contact_walk_excluded (L : List (ℤ × ℤ × ℤ)) (p K : ℤ)
    (hK : 1 ≤ K) (hp : (L.length:ℤ)*K^L.length < p)
    (hL : ∀ v ∈ L, |v.1| ≤ K ∧ |v.2.1| ≤ K ∧ |v.2.2| ≤ 1)
    (hpar : ∀ v ∈ L, parityContact v) (ho : L.length % 2 = 1) :
    ¬ contactWalk L p p := by
  intro hw
  exact odd_contact_products_unbalanced L hpar ho (bounded_contact_walk_balance L p K hK hp hL hw).1

#print axioms contact_parity_counts
#print axioms contact_parity_factors
#print axioms odd_power_two_unique
#print axioms odd_contact_products_unbalanced
#print axioms large_odd_contact_walk_excluded
end Erdos287
