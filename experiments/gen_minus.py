import json,sys,math
import gmpy2 as g
from pathlib import Path
w,prev=map(int,sys.argv[1:3]);j=json.load(open(sys.argv[3]));p,e,c=j['p'],j['e'],j['c'];q=g.mpz(j['q']);E=q+1
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)
def power(a,k):
 x=(g.mpz(a),q-1,g.mpz(1),g.mpz(0));r=(g.mpz(1),g.mpz(0),g.mpz(0),g.mpz(1))
 for i in bin(k)[2:]:
  r=mul(r,r)
  if i=='1':r=mul(r,x)
 return r
for a in range(j['a'],100):
 if g.jacobi(a*a-4,q)!=-1:continue
 if power(a,E)==(1,0,0,1) and g.gcd(power(a,E//p)[1],q)==1:break
else: raise ValueError('no witness')
print('Matrix witness',a,flush=True)
f=E.bit_length()+1
k=13590*c//5000
S=f"""module
public import W{prev}
public import MatrixPowMod
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
def w{w}P : Nat := {p}
def w{w}H : Nat := w{w}P^{e}
def w{w}N : Nat := {c}*w{w}H
def w{w}Q : Nat := w{w}N-1
def w{w}U : Nat := 13590*(w{w}Q/5000)
theorem w{w}PrimeP : w{w}P.Prime := by norm_num [w{w}P]
theorem w{w}PrimeQ : w{w}Q.Prime :=
  matrix_pocklington_fast w{w}P {e} w{w}Q w{w}N {a} {f} w{w}PrimeP
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem w{w}Window : intervalExcluded (w{w}Q+1) w{w}U :=
  prime_power_adjacent_window w{w}Q 0 w{w}P w{w}Q w{w}U 2 {k}
    w{w}PrimeQ w{w}PrimeP (by decide +kernel) (by decide +kernel)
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
"""
# For reversed pair need general window with independent prime-power exponents, not only second prime.
S=S.replace('public import MatrixPowMod','public import MatrixPowMod\npublic import ReversePowerWindow').replace('prime_power_adjacent_window w','prime_power_adjacent_window_both w').replace(f'w{w}Q 0 w{w}P w{w}Q',f'w{w}Q 0 w{w}P {e-1} w{w}Q')
Path(f'../restore/sources/W{w}.lean').write_text(S)
