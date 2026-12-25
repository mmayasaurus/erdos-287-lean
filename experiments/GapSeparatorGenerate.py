from math import gcd,lcm
from pathlib import Path
def ordergreedy(a,b):
 S=set(range(a,b+1));P=set();L=1;order=[]
 while S:
  cand=[]
  for d in S:
   Q=S-{d};L1=lcm(L,d);g=gcd(L1,lcm(*Q) if Q else 1)
   width=sum(int(e-1 in P or e+1 in P or e-1==d or e+1==d) for e in Q)
   cand.append((g.bit_length()+width,d))
  _,d=min(cand);order.append(d);S.remove(d);P.add(d);L=lcm(L,d)
 return order
def steps(a,b,order):
 S=set(range(a,b+1)); L=1;G=1;out=[]
 for d in order:
  S.remove(d);L=lcm(L,d);H=gcd(L,lcm(*S) if S else 1)
  N=[e for e in (d-1,d+1) if e in S]
  out.append((G,H,d,N,d in (a,b)))
  G=H
 return out
def leansteps(T):
 return '['+','.join(f'({A},{B},{d},'+('∅' if not N else '{'+','.join(map(str,N))+'}')+','+str(force).lower()+')' for A,B,d,N,force in T)+']'
p=Path('restore/sources/GapSeparatorFixture.lean')
s='''module
public import GapSeparatorMenu
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
abbrev SiteInstruction := ℕ×ℕ×ℕ×Finset ℕ×Bool
def runSiteSteps (S : List CutMaskState) (T : List SiteInstruction) : List CutMaskState :=
  T.foldl (fun s (A,B,d,N,f)=>oneSiteCarry A B d N f s) S
'''
for a,b in [(10,27),(24,65),(30,84),(2,6),(100,280)]:
 o=ordergreedy(a,b);T=steps(a,b,o);name=f'{a}_{b}'
 print(name,'first sites',o[:5])
 s+=f'def steps{name} : List SiteInstruction := {leansteps(T)}\n'
 s+=f'theorem steps{name}_result : ((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps{name} '+('' if a==2 else '=False ') + ':= by decide +kernel\n' if False else ''
 s+=f'theorem steps{name}_result : '+'¬'+f'(((1,∅):CutMaskState)∈runSiteSteps [(0,∅)] steps{name}) := by decide +kernel\n'
 s+=f'#print axioms steps{name}_result\n'
s+='end Erdos287\n';p.write_text(s)
