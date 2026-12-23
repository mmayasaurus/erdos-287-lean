from fractions import Fraction as F
from math import comb
from pathlib import Path
# Polynomial arrays in increasing order for Chebyshev T_n.
def add(a,b):
 return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def sc(a,s):return [x*s for x in a]
T=[[F(1)],[F(0),F(1)]]
for n in range(2,27):T.append(add([0]+sc(T[-1],2),sc(T[-2],-1)))
S=[1,3,5,7,9,11,15];D=[1,2,3,4,5,6,7,13]
def polys(w,g):
 f=[0];q=[1-sum(g)]
 for k,a in zip(S,w):f=add(f,sc(T[k],a))
 for k,a in zip(D,g):q=add(q,sc(T[2*k],a))
 diff=add(q,sc(f,-1));p=[];v=0
 for a in diff[:-1]:v+=a;p.append(v)
 assert diff[-1]==-v
 return f,q,p
def bern(a,l,h):
 n=len(a)-1;p=[sum(a[j]*comb(j,r)*l**(j-r)*(h-l)**r for j in range(r,n+1)) for r in range(n+1)]
 return [sum(p[r]*F(comb(k,r),comb(n,r)) for r in range(k+1)) for k in range(n+1)]
def certify(a):
 todo=[(F(-1),F(1),0)];done=[]
 while todo:
  l,h,depth=todo.pop();b=bern(a,l,h)
  if min(b)>=0:done.append((l,h,b));continue
  if depth>18:return None
  m=(l+h)/2;todo.extend([(l,m,depth+1),(m,h,depth+1)])
 return sorted(done)
# Shrink the optimized G weights a little to produce strict polynomial slack.
w=[F(23137,100000),F(23325,100000),F(18735,100000),F(14111,100000),F(9465,100000),F(7911,100000),F(3316,100000)]
g0=[F(19771,100000),F(21445,100000),F(16686,100000),F(11945,100000),F(7255,100000),F(4944,100000),F(2437,100000),F(237,100000)]
for scale in [F(999,1000),F(998,1000),F(995,1000),F(99,100),F(98,100)]:
 g=[x*scale for x in g0]
 f,G,a=polys(w,g);done=certify(a)
 print('scale',scale,'atom',1-sum(g),'pass',bool(done),'segments',len(done or []),flush=True)
 if done:break
assert done
def rat(x):return f'({x.numerator}/{x.denominator}:ℝ)'
def poly(a):return '+'.join(f'{rat(x)}*y^{k}' for k,x in enumerate(a) if x)
s=['module','public import Mathlib.Tactic.Ring','public import Mathlib.Tactic.Linarith','public import Mathlib.Basic.Real.Basic','@[expose] public section','namespace Erdos287',f'noncomputable def quadQ (y : ℝ) : ℝ := {poly(a)}']
n=len(a)-1
for i,(l,h,b) in enumerate(done):
 terms=' + '.join(f'{rat(c*comb(n,k))}*t^{k}*(1-t)^{n-k}' for k,c in enumerate(b))
 s += [f'private theorem qq{i} (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤quadQ ({rat(l)}+{rat(h-l)}*t) := by',f'  have he : quadQ ({rat(l)}+{rat(h-l)}*t) = {terms} := by unfold quadQ; ring','  rw [he]','  have hnon : 0≤1-t := by linarith','  positivity']
s+=['theorem quadQ_nonneg (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : 0≤quadQ y := by']
for i,(l,h,b) in enumerate(done):
 if i<len(done)-1:s += [f'  by_cases hs{i} : y≤{rat(h)}','  · '+f'have ht : 0≤(y-{rat(l)})/{rat(h-l)} := by linarith']
 else:s += [f'  have ht : 0≤(y-{rat(l)})/{rat(h-l)} := by linarith']
 indent='    ' if i<len(done)-1 else '  '
 s += [indent+f'have h1 : (y-{rat(l)})/{rat(h-l)}≤1 := by linarith',indent+f'have H := qq{i} ((y-{rat(l)})/{rat(h-l)}) ht h1',indent+'convert H using 1 <;> ring']
s+=['',f'noncomputable def quadF (y : ℝ) : ℝ := {poly(f)}',f'noncomputable def quadG (y : ℝ) : ℝ := {poly(G)}',
'theorem quad_majorant (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : |quadF y|≤quadG y := by',
'  have h : quadG y-quadF y=(1-y)*quadQ y := by unfold quadG quadF quadQ; ring',
'  have hp : 0≤(1-y)*quadQ y := mul_nonneg (by linarith) (quadQ_nonneg y hlo hhi)',
'  have h2 : quadG (-y)-quadF (-y)=(1-(-y))*quadQ (-y) := by unfold quadG quadF quadQ; ring',
'  have hp2 : 0≤(1-(-y))*quadQ (-y) := mul_nonneg (by linarith) (quadQ_nonneg (-y) (by linarith) (by linarith))',
'  have hf : quadF (-y) = -quadF y := by unfold quadF; ring',
'  have hg : quadG (-y) = quadG y := by unfold quadG; ring',
'  rw [hf,hg] at h2',
'  exact abs_le.mpr ⟨by linarith,by linarith⟩',
'#print axioms quad_majorant','end Erdos287']
Path('QuadMajorant.lean').write_text('\n'.join(s)+'\n')
print('w',w,'g',g,'atom',1-sum(g),'min coefficient',min(min(b) for _,_,b in done))
