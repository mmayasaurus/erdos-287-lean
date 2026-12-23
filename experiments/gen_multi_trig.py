from fractions import Fraction as F
from pathlib import Path
import contextlib,io
for script,base,pre,thm,pthm in [('three_site_exact.py','TripleMajorant','triple','triple_trig_majorant','triple_pair_majorant'),('truncated_three_exact.py','TruncatedTripleMajorant','truncTriple','truncated_triple_trig_majorant','trunc_triple_majorant'),('four_site_exact.py','QuadMajorant','quad','quad_trig_majorant','quad_majorant')]:
 env={};exec(Path(script).read_text(),env)
 S,D,w,g=map(env.get,['S','D','w','g']);atom=1-sum(g);rat=lambda x:f'({x.numerator}/{x.denominator}:ℝ)'
 lhs=' + '.join(f'{rat(a)}*Real.cos ({k}*x)' for a,k in zip(w,S))
 rhs=rat(atom)+' + '+' + '.join(f'{rat(a)}*Real.cos ({2*k}*x)' for a,k in zip(g,D))
 s=['module',f'public import {base}','public import CosPolynomialTransfer','@[expose] public section','namespace Erdos287','set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'theorem {thm} (x : ℝ) : |{lhs}| ≤ {rhs} := by']
 # Direct recurrences avoid Lean normalizing recursive cosPoly terms.
 for k in range(max(S+[2*k for k in D])+1):
  a=env['T'][k]
  term='+'.join(f'({v.numerator}/{v.denominator}:ℝ)*(Real.cos x)^{i}' for i,v in enumerate(a) if v)
  if k==0:pr='simp'
  elif k==1:pr='simp'
  else:
   prev='+'.join(f'({v.numerator}/{v.denominator}:ℝ)*(Real.cos x)^{i}' for i,v in enumerate(env['T'][k-1]) if v)
   prev2='+'.join(f'({v.numerator}/{v.denominator}:ℝ)*(Real.cos x)^{i}' for i,v in enumerate(env['T'][k-2]) if v)
   pr=f'\n    have hrec := Real.two_mul_cos_mul_cos x ({k-1}*x)\n    rw [show x-({k-1}:ℝ)*x = -({k-2}*x) by ring, Real.cos_neg, show x+({k-1}:ℝ)*x={k}*x by ring,hp{k-1},hp{k-2}] at hrec\n    calc _ = 2*Real.cos x*({prev})-({prev2}) := by linarith only [hrec]\n      _ = _ := by ring'
  s+=[f'  have hp{k} : Real.cos ({k}*x)={term} := by {pr}']
 s+=['  rw ['+','.join(f'hp{k}' for k in sorted(set(S+[2*k for k in D])))+']',f'  have h := {pthm} (Real.cos x) (Real.neg_one_le_cos x) (Real.cos_le_one x)',f'  unfold {pre}F {pre}G at h','  convert h using 1 <;> ring',f'#print axioms {thm}','end Erdos287']
 Path(base+'Trig.lean').write_text('\n'.join(s)+'\n')
