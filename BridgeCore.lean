module

public import Window
public import PowerCertificates

@[expose] public section

namespace Erdos287

def intervalExcluded (L U : Nat) : Prop :=
  ∀ (xs : List Nat) (M : Nat), Counterexample xs →
    M ∈ xs → (∀ d ∈ xs, d ≤ M) → L ≤ M → M ≤ U → False

theorem intervalExcluded_join (a b c d : Nat)
    (hab : intervalExcluded a b) (hcd : intervalExcluded c d)
    (hbc : c ≤ b+1) : intervalExcluded a d := by
  intro xs M hx hm hmax ha hd
  by_cases hb : M ≤ b
  · exact hab xs M hx hm hmax ha hb
  · exact hcd xs M hx hm hmax (by omega) hd

def bridgeH (q j : Nat) := q ^ (j+1)
def bridgeP (q j : Nat) := 2 * bridgeH q j + 1
def bridgeEnd (q j : Nat) := 27 * bridgeH q j / 5

theorem interval_power (q j a B f : Nat)
    (hq : 137 < q) (hp : 3 < bridgeP q j)
    (hB : 2 ≤ B) (hsmall : q < B*B)
    (hcert : Nat.gcd (trialProduct q (List.range' 2 (B-2))) q = 1)
    (hbound : bridgeP q j - 1 < 2^f)
    (ha : powModFuel a (bridgeP q j) f (bridgeP q j-1) = 1)
    (h2 : powModFuel a (bridgeP q j) f ((bridgeP q j-1)/2) ≠ 1)
    (hqp : powModFuel a (bridgeP q j) f ((bridgeP q j-1)/q) ≠ 1)
    (huQ : bridgeEnd q j < 6 * bridgeH q j)
    (huP : bridgeEnd q j < 3 * bridgeP q j)
    (hb : 0 < (bridgeP q j-1)/64)
    (huB : bridgeEnd q j ≤ 173*((bridgeP q j-1)/64)) :
    intervalExcluded (bridgeP q j) (bridgeEnd q j) := by
  have pq := no_proper_divisor_by_trial q B hB hsmall hcert
  have he : bridgeP q j-1 = 2*q^(j+1) := by simp [bridgeP,bridgeH]
  have pp := no_proper_divisor_of_power_order q (j+1) (bridgeP q j) a f
    (by omega) (by omega) he pq hbound ha h2 hqp
  intro xs M hx hm hmax hlo hhi
  exact certified_window_power q (bridgeH q j) (bridgeP q j) (bridgeEnd q j) j
    rfl rfl hq hp pq pp huQ huP hb huB xs M hx hm hmax hlo hhi
end Erdos287
