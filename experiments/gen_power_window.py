import sys,json
from pathlib import Path
w=int(sys.argv[1]); prev=int(sys.argv[2]); f=sys.argv[3]
j=json.load(open(f)); p,e,c,a=[j[x] for x in ('p','e','c','a')]; k=13590*c//5000
oldU='oneHitU' if prev==204 else f'w{prev}U'
S=f'''module
public import W{prev}
public import GeneralPowerWindow
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000

def w{w}P : Nat := {p}
def w{w}H : Nat := w{w}P^{e}
def w{w}N : Nat := {c}*w{w}H
def w{w}Q : Nat := w{w}N+1
def w{w}U : Nat := 13590*(w{w}N/5000)
theorem w{w}PrimeP : w{w}P.Prime := by norm_num [w{w}P]
theorem w{w}PrimeQ : w{w}Q.Prime :=
  prime_power_pocklington_fast w{w}P {e} w{w}Q {a} w{w}PrimeP
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem w{w}Window : intervalExcluded (w{w}N+1) w{w}U :=
  prime_power_adjacent_window w{w}P {e-1} w{w}Q w{w}N w{w}U {k} 2
    w{w}PrimeP w{w}PrimeQ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rfl)
theorem w{w}Complete : intervalExcluded 2 w{w}U :=
  intervalExcluded_join _ _ _ _ w{prev}Complete w{w}Window (by decide +kernel)
theorem gap_at_least_three_w{w} (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ w{w}U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact w{w}Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms w{w}PrimeQ
#print axioms w{w}Window
#print axioms gap_at_least_three_w{w}
end Erdos287
'''
Path(f'../restore/sources/W{w}.lean').write_text(S)
