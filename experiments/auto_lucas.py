"""Generate recursive Lean Lucas certificates for the moderate base prime."""
import sys,json
from sympy import factorint,primitive_root
from pathlib import Path
w=int(sys.argv[1]); f=sys.argv[2]
p=json.load(open(f))['p']
file=Path(f'../restore/sources/W{w}.lean')
if p<1000000:sys.exit()
s=file.read_text()
lemmas=[];done=set()
def name(n):return f'w{w}BasePrime{n}'
def gen(n):
 if n in done:return
 done.add(n)
 if n<1000000:
  lemmas.append(f'private theorem {name(n)} : Nat.Prime {n} := by norm_num')
  return
 f=factorint(n-1)
 root=int(primitive_root(n))
 for q in f:gen(q)
 pairs=','.join(f'({int(q)},{int(e)})' for q,e in f.items())
 rhs=' <;> first | '+ ' | '.join(f'exact {name(q)}' for q in f)
 lemmas.append(f'''private theorem {name(n)} : Nat.Prime {n} := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck (a:={root}) (factorization:=[{pairs}])
  · intro f hf
    simp at hf
    rcases hf with {'|'.join('rfl' for q in f)}{rhs}
  · decide +kernel''')
gen(p)
s=s.replace(f'theorem w{w}PrimeP : w{w}P.Prime := by norm_num [w{w}P]', '\n'.join(lemmas)+f'\ntheorem w{w}PrimeP : w{w}P.Prime := {name(p)}')
file.write_text(s)
