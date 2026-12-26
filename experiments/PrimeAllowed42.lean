import PrimeAllowedSites
namespace ConditionedHoles

def safe60 (n : ℕ) : Prop := n%60=4 ∨ n%60=5 ∨ n%60=9 ∨ n%60=51 ∨ n%60=55 ∨ n%60=56

theorem safe60_each (n : ℕ) (hn : safe60 n) :
    (3∣n-1 ∨ 4∣n-1 ∨ 5∣n-1) ∧
    (3∣n ∨ 4∣n ∨ 5∣n) ∧
    (3∣n+1 ∨ 4∣n+1 ∨ 5∣n+1) := by
  have h (n : ℕ) (hn : safe60 n) :
      (n-1)%3=0 ∨ (n-1)%4=0 ∨ (n-1)%5=0 := by
    unfold safe60 at hn
    rcases hn with h|h|h|h|h|h <;> omega
  have h1 : n%3=0 ∨ n%4=0 ∨ n%5=0 := by
    unfold safe60 at hn
    rcases hn with h|h|h|h|h|h <;> omega
  have h2 : (n+1)%3=0 ∨ (n+1)%4=0 ∨ (n+1)%5=0 := by
    unfold safe60 at hn
    rcases hn with h|h|h|h|h|h <;> omega
  simpa only [Nat.dvd_iff_mod_eq_zero] using And.intro (h n hn) (And.intro h1 h2)

theorem safe60_every42 (a : ℕ) : ∃ n,a≤n ∧ n < a+42 ∧ safe60 n := by
  let r := a%60
  have hr : r < 60 := Nat.mod_lt _ (by decide)
  let s := if r≤4 then 4 else if r≤5 then 5 else if r≤9 then 9 else if r≤51 then 51 else if r≤55 then 55 else if r≤56 then 56 else 64
  have hs : r≤s ∧ s < r+42 ∧ safe60 s := by
    dsimp [s]
    split_ifs <;> simp [safe60] <;> omega
  refine ⟨a+s-r,by omega,by omega,?_⟩
  have he : a+s-r=60*(a/60)+s := by dsimp [r] at *;omega
  rw [he]
  simp only [safe60,Nat.mul_add_mod]
  exact hs.2.2

theorem small_divisor_not_p_or_twop (n p : ℕ) (hp : p.Prime) (h7 : 7 < p)
    (h : 3∣n ∨ 4∣n ∨ 5∣n) : n≠p ∧ n≠2*p := by
  have h3 : ¬3∣p := by intro h; rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have h5 : ¬5∣p := by intro h; rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3' : ¬3∣2*p := by
    intro h
    have hh := (show Nat.Prime 3 by decide).dvd_mul.mp h
    rcases hh with hh|hh
    · omega
    · exact h3 hh
  have h5' : ¬5∣2*p := by
    intro h
    have hh := (show Nat.Prime 5 by decide).dvd_mul.mp h
    rcases hh with hh|hh
    · omega
    · exact h5 hh
  constructor
  · intro he
    subst n
    rcases h with h|h|h
    · exact h3 h
    · omega
    · exact h5 h
  · intro he
    subst n
    rcases h with h|h|h
    · exact h3' h
    · omega
    · exact h5' h

theorem safe60_allowed (F : Finset ℕ) (a b n : ℕ)
    (hF : ∀ d∈F,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p))
    (hn : safe60 n) (ha : a < n) (hb : n < b) :
    allowed F a b n := by
  obtain ⟨h1,h2,h3⟩ := safe60_each n hn
  refine ⟨ha,hb,?_,?_,?_⟩
  · intro h
    obtain ⟨p,hp,h7,he|he⟩ := hF n h
    · exact (small_divisor_not_p_or_twop n p hp h7 h2).1 he
    · exact (small_divisor_not_p_or_twop n p hp h7 h2).2 he
  · intro h
    obtain ⟨p,hp,h7,he|he⟩ := hF (n-1) h
    · exact (small_divisor_not_p_or_twop (n-1) p hp h7 h1).1 he
    · exact (small_divisor_not_p_or_twop (n-1) p hp h7 h1).2 he
  · intro h
    obtain ⟨p,hp,h7,he|he⟩ := hF (n+1) h
    · exact (small_divisor_not_p_or_twop (n+1) p hp h7 h3).1 he
    · exact (small_divisor_not_p_or_twop (n+1) p hp h7 h3).2 he
#print axioms safe60_allowed

theorem allowed_gap_42 (F : Finset ℕ) (a b N : ℕ) (v : ℕ→ℕ)
    (hv : StrictMono v) (hV : ∀ i < N,allowed F a b (v i))
    (hcover : ∀ n,allowed F a b n → ∃ i < N,v i=n)
    (hF : ∀ d∈F,∃ p,p.Prime ∧ 7 < p ∧ (d=p ∨ d=2*p)) :
    ∀ i,i+1 < N → v (i+1)≤v i+42 := by
  intro i hi
  by_contra h
  obtain ⟨n,hn1,hn2,hn3⟩ := safe60_every42 (v i+1)
  have hnI : v i < n ∧ n < v (i+1) := by omega
  have hna : a < n := (hV i (by omega)).1.trans hnI.1
  have hnb : n < b := hnI.2.trans (hV (i+1) hi).2.1
  obtain ⟨j,hj,hje⟩ := hcover n (safe60_allowed F a b n hF hn3 hna hnb)
  have hj1 : i < j := by
    by_contra hn
    have hh := hv.monotone (by omega : j ≤ i)
    omega
  have hj2 : j < i+1 := by
    by_contra hn
    have hh := hv.monotone (by omega : i+1 ≤ j)
    omega
  omega
#print axioms allowed_gap_42
end ConditionedHoles
