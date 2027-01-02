from pathlib import Path
from math import lcm
import sys
sys.set_int_max_str_digits(0)
# Read the attributed Sloan certificate. Group adjacent rows into
# relatively small kernel proofs. The range begins in existing coverage.
top=Path(__file__).resolve().parent
out=top/'replay'
rows=(top/'sloan-certificate.txt').read_text().splitlines()
data=[]
for row in rows:
 if not row.startswith('E '): continue
 h,t,m,c,b,a,r=map(int,row.split()[1:])
 if h <11836 or h >=11893:continue
 assert t%b==0 and abs(c-b)==1
 T=t//b*c; p=(t<<m)+1; q=(T<<m)+1
 x=min(c*p,b*q);assert max(c*p,b*q)==x+1
 upper=(2<<h)-1
 low=2**h
 assert x+1<=low<=upper and 10*upper<=27*x
 K=upper//min(p,q)
 data.append((h,t,m,c,b,a,r,T,p,q,x,K))
assert len(data)==57
header='import Compute\nopen Windows\nset_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option exponentiation.threshold 50000\n'
def pc(t,m,w):
 while t>=2**m and t%2==0:t//=2;m+=1
 assert 0<t<2**m
 return f'(PrimeCert.large 0x{t:x} {m} {w} {t.bit_length()} (by decide +kernel))'
def join(rs):
 if len(rs)==1:return rs[0][1]
 m=len(rs)//2
 return f'(Chain.join {rs[m-1][0]}\n {join(rs[:m])}\n {join(rs[m:])})'
L=1; Klast=0;blocks=[]
for i in range(0,len(data),12):
 batch=data[i:i+12]
 K=max(d[-1] for d in batch);D=lcm(*range(1,K+1))
 assert all(K*D<min(d[8:10]) for d in batch)
 name=f'SloanEarlier{i:04d}'
 s=header+f'private theorem den : dividesThrough 0x{D:x} {K} = true := by decide +kernel\nprivate theorem pos : 0 < (0x{D:x}:Nat) := by decide +kernel\n'
 terms=[]
 for h,t,m,c,b,a,r,T,p,q,x,k in batch:
  if c<b: left,right=pc(t,m,a),pc(T,m,r); site=f'({c}*number 0x{t:x} {m})'
  else: left,right=pc(T,m,r),pc(t,m,a);site=f'({b}*number 0x{T:x} {m})'
  terms.append((f'(2^{h+1}-1)',f'(Chain.row {site} {left} {right} den pos (by decide +kernel))'))
 lo=f'2^{batch[0][0]}';hi=terms[-1][0]
 s+=f'theorem {name} : Chain ({lo}) {hi} :=\n'+join(terms)+'\n#print axioms '+name+'\n'
 f=out/(name+'.lean')
 if not f.exists() or f.read_text()!=s:f.write_text(s)
 blocks.append((hi,name,lo))
# incremental grouped joins so even an interrupted replay is useful
for i in range(0,len(blocks),10):
 group=blocks[i:i+10]; name=f'SloanEarlierJoin{i:04d}'
 s=''.join(f'import {nm}\n' for _,nm,_ in group)+header.split('import Compute\n')[1]
 if i:
  prev=f'SloanEarlierJoin{i-10:04d}';s=f'import {prev}\n'+s
  terms=[(blocks[i-1][0],prev)]+[(hi,nm) for hi,nm,_ in group]
 else: terms=[(hi,nm) for hi,nm,_ in group]
 s+=f'theorem {name} : Chain (2^11836) {group[-1][0]} :=\n'+join(terms)+'\n#print axioms '+name+'\n'
 f=out/(name+'.lean')
 if not f.exists() or f.read_text()!=s:f.write_text(s)
print(len(blocks),'blocks',len(data),'rows',[x[1] for x in blocks[:3]])
print('first',blocks[0], 'last',blocks[-1])
