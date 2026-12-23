import math,sys
from sympy import factorint
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
lines=Path(sys.argv[1]).read_text().splitlines(); A,U,K=map(int,lines[0].split())
path=[tuple(map(int,l.split())) for l in lines[1:K+1]]
pins=[(abs(x),abs(x)+(1 if x>0 else -1)) for l in lines[K+1:] for x in map(int,l.split())]
@lru_cache(None)
def prime(x):
 p=max(factorint(x));assert p*p>U;return int(p)
def triangle(x):return [(x-1,x),(x,x+1),((x-1)//2,(x+1)//2)]
core=triangle(path[0][0])+[(b,c) for (a,b),(c,d) in zip(path,path[1:])]+triangle(path[-1][1])
active=defaultdict(set);fixed=defaultdict(set)
for e in core:
 for x in e:active[prime(x)].add(x)
for x,y in pins:fixed[prime(x)].add(x)
def L(xs):return '['+','.join(map(str,xs))+']'
out=['module','public import RowRequestBridge','public import Mathlib.Data.Nat.Prime.Basic','@[expose] public section','namespace Erdos287','set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option exponentiation.threshold 100000']
checks={}
def cert(p,req):
 req=tuple(sorted(req));key=(p,req)
 if key in checks:return checks[key]
 lo=(A+p-1)//p;hi=U//p;cs=list(range(lo,hi+1));D=math.lcm(*cs);R=[x//p for x in req];assert all(x in cs for x in R)
 mask=(1<<p)-1;bits=1
 for c in cs:
  w=D//c%p;rot=((bits<<w)|(bits>>(p-w)))&mask;bits=rot if c in R else bits|rot
 assert not bits&1,(p,req)
 name='rosa_row_'+str(len(checks));checks[key]=name
 out.extend([f'private theorem {name} (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)',
 f'    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,{A}≤d ∧ d≤{U})',
 f'    (hr : ∀ c∈{L(R)}, {p}*c∈xs) : False := by',
 f'  apply forbidden_row_request {p} {D} xs (List.range\' {lo} {len(cs)}) {L(R)} (by decide) _ hpos he (by decide) _ (by decide +kernel) hr (by decide +kernel)',
 f'  · intro r hd h1 h2; have hp : Nat.Prime {p} := by decide; have h := (Nat.dvd_prime hp).mp hd; omega',
 f'  · apply bounded_row_sublist {p} {A} {U} xs _ (by decide) ho hb (by decide)',
 f'    intro k hk1 hk2; apply List.mem_range\'.mpr; exact ⟨k-{lo},by omega,by omega⟩',''])
 return name
pinchecks=[(x,y,cert(prime(y),[y])) for x,y in pins]
rowchecks=[(p,sorted(req|fixed[p]),cert(p,req|fixed[p])) for p,req in sorted(active.items())]
out += [f'theorem rosa_55_row_conflict (xs : List Nat) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)',f'    (ho : xs.Pairwise (· < ·)) (hb : ∀ d∈xs,{A}≤d ∧ d≤{U})',f'    (hg : ∀ n, {min(min(e) for e in core+pins)}≤n → n<{max(max(e) for e in core+pins)} → n∈xs ∨ n+1∈xs) : False := by']
for x,y,name in pinchecks:
 out += [f'  have pin{x} : {x}∈xs := by',f'    have homit : {y}∉xs := by',f'      intro hy',f'      apply {name} xs hpos he ho hb',f'      intro c hc; simp at hc; subst c; exact hy',f'    have gap := hg {min(x,y)} (by decide) (by decide)',f'    exact gap.resolve_{"right" if x<y else "left"} homit']
for p,req,name in rowchecks:
 a,b=sorted(active[p]);out += [f'  have conflict{p} : {a}∈xs → {b}∈xs → False := by',f'    intro ha hb\'',f'    apply {name} xs hpos he ho hb',f'    intro c hc; simp at hc',f'    rcases hc with '+ ' | '.join(['rfl']*len(req)),]
 for x in req:out += ['    · exact '+('ha' if x==a else "hb'" if x==b else f'pin{x}')]
# triangle forcing via local contradiction
for x in (path[0][0],path[-1][1]):
 a,b=x-1,x+1;ha,hb=a//2,b//2
 out += [f'  have force{x} : {x}∈xs := by',f'    apply Classical.byContradiction','    intro hx',f'    have ga := hg {a} (by decide) (by decide)',f'    have gb := hg {x} (by decide) (by decide)',f'    have ha : {a}∈xs := ga.resolve_right hx',f'    have hb : {b}∈xs := gb.resolve_left hx']
 for y,z,v in [(a,ha,'ha'),(b,hb,'hb')]:
  pr=prime(y);u,w=sorted(active[pr]);args=f'{v} hz' if y==u else f'hz {v}'
  out += [f'    have omit{z} : {z}∉xs := by intro hz; exact conflict{pr} {args}']
 out += [f'    exact (hg {ha} (by decide) (by decide)).elim omit{ha} homit{hb}']
# propagate
out += [f'  have step0 : {path[0][0]}∈xs := force{path[0][0]}']
for i,(a,b) in enumerate(path):
 pr=prime(a);u,w=sorted(active[pr]);args=f'step{i} hh' if a==u else f'hh step{i}'
 out += [f'  have drop{i} : {b}∉xs := by intro hh; exact conflict{pr} {args}']
 if i+1<len(path):
  c=path[i+1][0];out += [f'  have step{i+1} : {c}∈xs := (hg {min(b,c)} (by decide) (by decide)).resolve_{"left" if b<c else "right"} drop{i}']
out += [f'  exact drop{len(path)-1} force{path[-1][1]}','#print axioms rosa_55_row_conflict','end Erdos287']
Path('Rosa55Path.lean').write_text('\n'.join(out)+'\n');print('certificates',len(checks),'lines',len(out),'core',len(core),'pins',len(pins))
# Keep row certificates in digestible modules for independent checking.
s=Path('Rosa55Path.lean').read_text();header=s.split('private theorem',1)[0];t=s.index('theorem rosa_55_row_conflict');core=s[t:];body=s[len(header):t]
import re
rows=[r for r in re.split(r'(?=private theorem rosa_row_)',body) if r.strip()]
for i in range(0,len(rows),40):
 f=f'Rosa55Rows{i//40:02}';Path(f+'.lean').write_text(header+''.join(rows[i:i+40]).replace('private theorem','theorem')+'end Erdos287\n')
mods=''.join(f'public import Rosa55Rows{i:02}\n' for i in range((len(rows)+39)//40))
Path('Rosa55Path.lean').write_text(header.replace('public import RowRequestBridge\n',mods)+core)
# Construct shared compact certificates for all row primes.
import sympy as sp
done={2};proofs=[]
def prime_cert(n):
 if n in done:return
 fs=[int(f) for f,m in sp.factorint(n-1).items() for _ in range(m)]
 for f in fs:prime_cert(f)
 wit=int(sp.primitive_root(n));chain='PrimeFactors.nil'
 for f in reversed(fs):chain=f'(PrimeFactors.cons {"primeNatTwo" if f==2 else f"rosaPrime{f}"} ({chain}))'
 proofs.append(f'theorem rosaPrime{n} : IsPrimeNat {n} :=\n  primeNatOfCompact {n} {wit} {n.bit_length()} {fs} (by decide +kernel) (by decide +kernel) {chain} (by decide +kernel) (by decide +kernel) (by decide +kernel)')
 done.add(n)
for p,req in checks:prime_cert(p)
Path('Rosa55Primes.lean').write_text('module\npublic import CompactPrime\n@[expose] public section\nnamespace Erdos287\nset_option maxHeartbeats 0\n'+'\n'.join(proofs)+'\nend Erdos287\n')
for f in Path('.').glob('Rosa55Rows*.lean'):
 s=f.read_text().replace('public import Mathlib.Data.Nat.Prime.Basic','public import Rosa55Primes')
 s=re.sub(r'  · intro r hd h1 h2; have hp : Nat.Prime (\d+) := by decide; have h := \(Nat.dvd_prime hp\).mp hd; omega',r'  · exact rosaPrime\1.2',s)
 f.write_text(s)
f=Path('Rosa55Path.lean');f.write_text(f.read_text().replace('public import Mathlib.Data.Nat.Prime.Basic\n',''))
