from fractions import Fraction as F
from math import comb
from pathlib import Path
# Exact polynomial difference for the 2w,3w law.
def coeff(d):
 f=[0,3-2*d,0,-10+10*d,0,8-8*d,0]
 g=[F(1,2)-d/4+(F(1,4)+5*d/4)-(F(1,4)-d),0,-8*(F(1,4)+5*d/4)+18*(F(1,4)-d),0,8*(F(1,4)+5*d/4)-48*(F(1,4)-d),0,32*(F(1,4)-d)]
 q=[];s=0
 for a,b in zip(g[:-1],f[:-1]):s+=a-b;q.append(s)
 assert g[-1]-f[-1]==-s
 return q
def bern(a,l,h):
 p=[sum(a[j]*comb(j,r)*l**(j-r)*(h-l)**r for j in range(r,6)) for r in range(6)]
 return [sum(p[r]*F(comb(k,r),comb(5,r)) for r in range(k+1)) for k in range(6)]
def rat(x):return f'({x.numerator}/{x.denominator}:ℝ)'
def poly(a):return '+'.join(f'{rat(x)}*y^{k}' for k,x in enumerate(a))
d=F(47,2000);a=coeff(d)
todo=[(F(-1),F(1),0)];done=[]
while todo:
 l,h,depth=todo.pop();b=bern(a,l,h)
 if min(b)>=0:done.append((l,h,b));continue
 assert depth<20
 m=(l+h)/2;todo.extend([(l,m,depth+1),(m,h,depth+1)])
done.sort()
s=['module','public import Mathlib.Tactic.Ring','public import Mathlib.Tactic.Linarith','public import Mathlib.Basic.Real.Basic','@[expose] public section','namespace Erdos287',f'noncomputable def betterQ (y : ℝ) : ℝ := {poly(a)}']
for i,(l,h,b) in enumerate(done):
 terms=' + '.join(f'{rat(c*comb(5,k))}*t^{k}*(1-t)^{5-k}' for k,c in enumerate(b))
 s += [f'private theorem bq{i} (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤betterQ ({rat(l)}+{rat(h-l)}*t) := by',f'  have he : betterQ ({rat(l)}+{rat(h-l)}*t) = {terms} := by unfold betterQ; ring','  rw [he]','  have hnon : 0≤1-t := by linarith','  positivity']
s+=['theorem betterQ_nonneg (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : 0≤betterQ y := by']
for i,(l,h,b) in enumerate(done):
 if i<len(done)-1:s += [f'  by_cases hs{i} : y≤{rat(h)}','  · '+f'have ht : 0≤(y-{rat(l)})/{rat(h-l)} := by linarith']
 else:s += [f'  have ht : 0≤(y-{rat(l)})/{rat(h-l)} := by linarith']
 indent='    ' if i<len(done)-1 else '  '
 s += [indent+f'have h1 : (y-{rat(l)})/{rat(h-l)}≤1 := by linarith',indent+f'have H := bq{i} ((y-{rat(l)})/{rat(h-l)}) ht h1',indent+'convert H using 1 <;> ring']
s+=['',
'noncomputable def pairF (y : ℝ) : ℝ := (1-(47/2000:ℝ))*((2*y^2-1)*(4*y^3-3*y))+(47/2000:ℝ)*y',
'noncomputable def pairG (y : ℝ) : ℝ := (2+(8*y^4-8*y^2+1)+(32*y^6-48*y^4+18*y^2-1))/4 + (47/2000:ℝ)*(((8*y^4-8*y^2+1)-1)/4+(8*y^4-8*y^2+1)-(32*y^6-48*y^4+18*y^2-1))',
'theorem better_pair_majorant (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : |pairF y|≤pairG y := by',
'  have h : pairG y-pairF y=(1-y)*betterQ y := by unfold pairG pairF betterQ; ring',
'  have hp : 0≤(1-y)*betterQ y := mul_nonneg (by linarith) (betterQ_nonneg y hlo hhi)',
'  have h2 : pairG (-y)-pairF (-y)=(1-(-y))*betterQ (-y) := by unfold pairG pairF betterQ; ring',
'  have hp2 : 0≤(1-(-y))*betterQ (-y) := mul_nonneg (by linarith) (betterQ_nonneg (-y) (by linarith) (by linarith))',
'  have hf : pairF (-y) = -pairF y := by unfold pairF; ring',
'  have hg : pairG (-y) = pairG y := by unfold pairG; ring',
'  rw [hf,hg] at h2',
'  exact abs_le.mpr ⟨by linarith,by linarith⟩',
'#print axioms better_pair_majorant','end Erdos287']
Path('BetterPairMajorant.lean').write_text('\n'.join(s)+'\n')
print('d',d,'segments',len(done),'min coefficient',min(min(b) for _,_,b in done))
