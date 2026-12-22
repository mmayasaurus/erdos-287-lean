module

public import CoverLCM
public import TwoAdicCertificates

@[expose] public section

namespace Erdos287

def lucasChecks (q p a f : Nat) : Prop :=
  p-1 < 2^f ∧ powModFuel a p f (p-1) = 1 ∧
  powModFuel a p f ((p-1)/2) ≠ 1 ∧ powModFuel a p f ((p-1)/q) ≠ 1

instance (q p a f : Nat) : Decidable (lucasChecks q p a f) := by
  unfold lucasChecks
  infer_instance

def runP (h j : Nat) := h*2^j+1
def runQ (h j i : Nat) := runP h j*2^i+1
def runN (h j i : Nat) := runP h j*2^i

theorem replay_one (h j i g a B f k U : Nat)
    (hh : 1 < h) (hp : 1 < runP h j) (hq : 1 < runQ h j i)
    (hB : 2 ≤ B) (hs : h < B*B)
    (hc : Nat.gcd (trialProduct h (List.range' 2 (B-2))) h = 1)
    (lp : lucasChecks h (runP h j) g f)
    (lq : lucasChecks (runP h j) (runQ h j i) a f)
    (hkp : U < (k+1)*runP h j) (hlq : U < 3*runQ h j i)
    (hwp : ((List.range' 1 k).map (fun d => listLCM (List.range' 1 k)/d)).sum < runP h j)
    (hwq : 3 < runQ h j i)
    (hb : 0 < runN h j i/64) (hu : U ≤ 173*(runN h j i/64)) :
    intervalExcluded (runQ h j i) U := by
  have pd := no_proper_divisor_by_trial h B hB hs hc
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
