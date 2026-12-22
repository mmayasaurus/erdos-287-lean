module

public import CompositeOrder

@[expose] public section

namespace Erdos287

def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → 1 < d → d < p → False

theorem primeNatTwo : IsPrimeNat 2 := ⟨by decide, by intro d hd h1 h2; omega⟩

inductive PrimeFactors : List Nat → Prop
  | nil : PrimeFactors []
  | cons {p fs} : IsPrimeNat p → PrimeFactors fs → PrimeFactors (p::fs)

theorem PrimeFactors.all {fs : List Nat} (h : PrimeFactors fs) (p : Nat)
    (hp : p ∈ fs) : IsPrimeNat p := by
  induction h with
  | nil => simp at hp
  | @cons q qs hq hr ih =>
    rcases List.mem_cons.mp hp with he | hmem
    · exact he.symm ▸ hq
    · exact ih hmem

def shortChecks (p a f : Nat) : List Nat → Bool
  | [] => true
  | q::qs => (powModFuel a p f ((p-1)/q) != 1) && shortChecks p a f qs

theorem shortChecks_sound (p a f : Nat) (fs : List Nat) (h : shortChecks p a f fs = true)
    (q : Nat) (hq : q ∈ fs) : powModFuel a p f ((p-1)/q) ≠ 1 := by
  induction fs with
  | nil => simp at hq
  | cons r tail ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hq with he | ht
    · subst q
      exact bne_iff_ne.mp hh.1
    · exact ih hh.2 ht

theorem primeNatOfCompact (p a f : Nat) (fs : List Nat)
    (hp : 1 < p) (hf : natProduct fs = p-1) (hfs : PrimeFactors fs)
    (bound : p-1 < 2^f) (hfull : powModFuel a p f (p-1) = 1)
    (hshort : shortChecks p a f fs = true) : IsPrimeNat p :=
  ⟨hp, no_proper_divisor_of_factored_order p a f fs hp hf hfs.all bound hfull
      (shortChecks_sound p a f fs hshort)⟩

#print axioms primeNatOfCompact
theorem replay_one_prime (h j i g a f k U : Nat)
    (hh : 1 < h) (hp : 1 < runP h j) (hq : 1 < runQ h j i)
    (pd : ∀ d, d ∣ h → 1 < d → d < h → False)
    (lp : lucasChecks h (runP h j) g f)
    (lq : lucasChecks (runP h j) (runQ h j i) a f)
    (hkp : U < (k+1)*runP h j) (hlq : U < 3*runQ h j i)
    (hwp : ((List.range' 1 k).map (fun d => listLCM (List.range' 1 k)/d)).sum < runP h j)
    (hwq : 3 < runQ h j i)
    (hb : 0 < runN h j i/64) (hu : U ≤ 173*(runN h j i/64)) :
    intervalExcluded (runQ h j i) U := by
  have pe : runP h j - 1 = h * 2^j := by simp [runP]
  have pp := no_proper_divisor_of_two_adic_order h j (runP h j) g f hh hp pe pd
    lp.1 lp.2.1 lp.2.2.1 lp.2.2.2
  have qe : runQ h j i-1 = runP h j*2^i := by simp [runQ]
  have qp := no_proper_divisor_of_two_adic_order (runP h j) i (runQ h j i) a f hp hq qe pp
    lq.1 lq.2.1 lq.2.2.1 lq.2.2.2
  have hpn : runP h j ∣ runN h j i := Nat.dvd_mul_right _ _
  have hqn : runQ h j i ∣ runN h j i+1 := Nat.dvd_refl _
  exact interval_adjacent_prime_multiples (runP h j) (runQ h j i) (runN h j i)
    U (listLCM (List.range' 1 k)) 2 k 2 hp hq pp qp hpn hqn hkp hlq
    (lcm_cofactors k) (by simp [List.range']) hwp hwq hb hu
end Erdos287
