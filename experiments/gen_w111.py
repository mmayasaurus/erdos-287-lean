from pathlib import Path
import json,sys
r=json.load(open(sys.argv[1]));w=int(sys.argv[2]);prior=w-1
p=(r['t']<<r['m'])+1;q=(r['tq']<<r['m'])+1
# orient smaller adjacent multiple as p
if r['a']*p>r['b']*q:
 for a,b in [('a','b'),('t','tq'),('wp','wq'),('k','l')]:r[a],r[b]=r[b],r[a]
 p,q=q,p
assert r['a']*p+1==r['b']*q
prefix=f'w{w}'
s=f'''module
public import W{prior}
public import OMAProth
public import OMAExtendedInterval
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def {prefix}P : Nat := {r['t']}*2^{r['m']}+1
def {prefix}Q : Nat := {r['tq']}*2^{r['m']}+1
def {prefix}N : Nat := {r['a']}*{prefix}P
def {prefix}U : Nat := {r['U']}
'''
for v,c,witness in [('P','t','wp'),('Q','tq','wq')]:
 p1=(r[c]<<r['m'])+1
 s+=f'''private theorem {prefix}Prime{v} : IsPrimeNat {prefix}{v} :=
  oma_proth {prefix}{v} {r['m']-1} {r[witness]} {p1.bit_length()} (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
s+=f'''theorem {prefix}Window : intervalExcluded ({prefix}N+1) {prefix}U :=
  oma_adjacent_window_tight {prefix}P {prefix}Q {prefix}N {prefix}U {r['k']} {r['l']}
    {prefix}PrimeP.1 {prefix}PrimeQ.1 {prefix}PrimeP.2 {prefix}PrimeQ.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem {prefix}Complete : intervalExcluded 2 {prefix}U :=
  intervalExcluded_join _ _ _ _ w{prior}Complete {prefix}Window (by decide +kernel)
theorem gap_at_least_three_{prefix} (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ {prefix}U) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a+3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact {prefix}Complete xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms {prefix}Window
#print axioms gap_at_least_three_{prefix}
end Erdos287
'''
Path(f'W{w}.lean').write_text(s)
