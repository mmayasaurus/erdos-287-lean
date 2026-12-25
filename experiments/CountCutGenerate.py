from pathlib import Path
from math import lcm
import sys
a,b,c=map(int,sys.argv[1:])
D=lcm(*range(a,b+1));K=c-a;N=b-a-1
# each entry pair previous true/false
T={(k,l):((0,0),(0,0)) if k==0 and l==0 else (None,None) for k in range(K+1) for l in range(N+1)}
def merge(x,y):
 if x is None:return y
 if y is None:return x
 return min(x[0],y[0]),max(x[1],y[1])
def s(v):return 'none' if v is None else f'some ({v[0]},{v[1]})'
def tab(T):
 return '#['+',\n'.join('#['+','.join(f'({s(T[k,l][0])},{s(T[k,l][1])})' for l in range(N+1))+']' for k in range(K+1))+']'
p=Path(f'../restore/sources/CountCut{b}.lean')
with p.open('w') as f:
 f.write(f'module\npublic import CutCountEnvelope\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\ndef cutD{b}:ℕ:={D}\n')
 f.write(f'def cutT{b}_{b}:CountTable:={tab(T)}\ntheorem cutTEq{b}_{b}:countTable cutD{b} {c} {K} {N} (List.range\' {b} 0)=cutT{b}_{b}:=by decide +kernel\n')
 for d in range(b-1,a,-1):
  g=int(d<=c);u={}
  for k in range(K+1):
   for l in range(N+1):
    v=T[k-g,l-1][0] if k>=g and l>=1 else None
    if v is not None:v=(D//d+v[0],D//d+v[1])
    u[k,l]=(merge(v,T[k,l][1]),v)
  T=u
  f.write(f'def cutT{b}_{d}:CountTable:={tab(T)}\n')
  f.write(f'theorem cutTEq{b}_{d}:countTable cutD{b} {c} {K} {N} (List.range\' {d} {b-d})=cutT{b}_{d}:=by\n  change countTable cutD{b} {c} {K} {N} ({d}::List.range\' {d+1} {b-d-1})=_\n  rw [countTable_cons_eq cutD{b} {c} {K} {N} {d} _ _ cutTEq{b}_{d+1}]\n  decide +kernel\n')
 f.write(f'theorem cutCheck{b}:allCountsExcluded (countTable cutD{b} {c} {K} {N} (List.range\' {a+1} {N})) true {K} {N} (cutD{b}-cutD{b}/{a}-cutD{b}/{b})=true:=by\n  rw [cutTEq{b}_{a+1}]\n  decide +kernel\n')
 f.write(f'theorem cutExclusion{b} (B:List ℕ) (ho:B.Pairwise (·<·)) (hb:∀ d∈B,{a}≤d∧d≤{b}) (hends:{a}∈B∧{b}∈B) (hg:∀ d,{a}≤d→d<{b}→d∈B∨d+1∈B) (hs:unitSum B=1):False:=by\n  exact count_gap_interval_obstruction {a} {b} {c} cutD{b} {K} {N} B (by decide) (by decide +kernel) ho hb hends hg (by decide) (by decide) cutCheck{b} hs\n#print axioms cutExclusion{b}\nend Erdos287\n')
