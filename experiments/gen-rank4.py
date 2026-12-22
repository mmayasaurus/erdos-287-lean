import json,math
d=json.load(open('rank4-data.json'));rows=d['rows'];groups=d['groups'];C=1373
lo,hi=12200,36755
def data(p):
 a=(lo+p-1)//p;b=hi//p;return a,b-a+1,math.lcm(*range(a,b+1))
def name(n):return str(n)
pre='''module
public import RosaBox
public import RequestEnumerate
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

theorem rank4_wider_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 12200 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 36755)
    (hl : ∃ d ∈ xs, d ≤ 12356) (hr : ∃ d ∈ xs, 36429 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
'''
base=open('RosaBox.lean').read()
cover=base[base.index('  have cover (p a K'):base.index('  have r283 :=')].replace('245','12200').replace('792','36755')
import sympy as sp
proofs=[];done={2}
def cert(N):
 if N in done:return
 fs=[int(f) for f,k in sp.factorint(N-1).items() for _ in range(k)]
 for f in fs:cert(f)
 wit=int(sp.primitive_root(N));chain='PrimeFactors.nil'
 for f in reversed(fs):chain=f'(PrimeFactors.cons {"primeNatTwo" if f==2 else f"rank4Prime{f}"} ({chain}))'
 proofs.append(f'private theorem rank4Prime{N} : IsPrimeNat {N} :=\n  primeNatOfCompact {N} {wit} {N.bit_length()} {fs} (by decide +kernel) (by decide +kernel) {chain} (by decide +kernel) (by decide +kernel) (by decide +kernel)')
 done.add(N)
for row in rows:cert(row['p'])
pre=pre.replace('theorem rank4_wider_box','\n'.join(proofs)+'\n\ntheorem rank4_wider_box')
s=pre+cover
checks=[]
# use Boolean primality finite list, no huge Fin deciders
for r in rows:
 p=r['p'];a,K,A=data(p)
 s+=f'''  have row{p} := confined_row_choices {p} {A} {a} {K} xs rank4Prime{p}.1 rank4Prime{p}.2 hg hp he
    (cover {p} {a} {K} (by decide) (by decide) (by decide)) (by decide +kernel)
'''
# Get omission pins, allow equality of extreme bracket through omission itself when needed.
seen_pins=set()
for r in rows:
 for aux in r['aux']:
  if aux['n'] in seen_pins: continue
  seen_pins.add(aux['n'])
  n,v,q,j=(aux[k] for k in ['n','v','q','j']); a,K,A=data(q)
  checks.append(f"private theorem ck{q}_{j} : (requestSums {q} {A} [{j}] (List.range' {a} {K})).contains 0 = false := by decide +kernel")
  s+=f'''  have omit{v} : {v} ∉ xs := by
    intro hv
    apply forbidden_request_enum {q} {A} [{j}] (List.range' {a} {K}) (by decide +kernel) ck{q}_{j} _ row{q}.1 row{q}.2
    intro k hk _
    have e : k = {j} := by simpa using hk
    subst k
    exact (confined_row_mem_iff xs {q} {j} (by decide)).2 hv
  have pin{n} : {n} ∈ xs := by
    by_cases hn : {n} ∈ xs
    · exact hn
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
'''
  b=min(n,v);c=max(n,v)
  h1=f"by omega" if b>12356 else f"by have : l ≠ {b} := fun e => {'hn' if b==n else f'omit{v}'} (e ▸ hlm); omega"
  h2=f"by omega" if c<36429 else f"by have : r ≠ {c} := fun e => {'hn' if c==n else f'omit{v}'} (e ▸ hrm); omega"
  s+=f"      exact no_internal_two_omissions xs {b} hg ⟨l,hlm,{h1}⟩ ⟨r,hrm,{h2}⟩ {'hn' if b==n else f'omit{v}'} {'hn' if c==n else f'omit{v}'}\n"
# generate pair/triple conflict function with membership request dispatch by simp/cases.
def conflict(p,req,needed,N):
 a,K,A=data(p);r=next(r for r in rows if r['p']==p)
 checks.append(f"private theorem ck_{N} : (requestSums {p} {A} {req} (List.range' {a} {K})).contains 0 = false := by decide +kernel")
 s=f"  have {N} : "+' → '.join(str(p*k)+' ∈ xs' for k in needed)+" → False := by\n"
 s+='    intro '+' '.join(f'h{k}' for k in needed)+'\n'
 s+=f"    apply forbidden_request_enum {p} {A} {req} (List.range' {a} {K}) (by decide +kernel) ck_{N} _ row{p}.1 row{p}.2\n    intro k hk _\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk\n"
 s+='    rcases hk with '+' | '.join('rfl' for k in req)+'\n'
 for k in req:s+=f"    · exact (confined_row_mem_iff xs {p} {k} (by decide)).2 "+(f"h{k}" if k in needed else f"pin{p*k}")+"\n"
 return s
for r in rows:
 p=r['p']
 if r['contacts'] and p!=C:s+=conflict(p,r['pins']+r['contacts'],r['contacts'],f'clash{p}')
# Each attachment cycle starts and ends with the same physical site.
# If that site were omitted, its neighbors propagate around the cycle and force it.
def edge(t):return (abs(t),abs(t)+(1 if t>0 else -1))
def row(n):return next(r for r in rows if n%r['p']==0)
def force(keep,prev,omit,tag,indent):
 b,c=sorted([keep,prev]);assert c==b+1
 h1=f"by omega" if b>12356 else f"by have : l ≠ {b} := fun e => {omit if b==prev else 'hh'} (e ▸ hlm); omega"
 h2=f"by omega" if c<36429 else f"by have : r ≠ {c} := fun e => {omit if c==prev else 'hh'} (e ▸ hrm); omega"
 return f"""{" "*indent}have {tag} : {keep} ∈ xs := by
{" "*(indent+2)}by_cases hh : {keep} ∈ xs
{" "*(indent+2)}· exact hh
{" "*(indent+2)}· exfalso
{" "*(indent+4)}obtain ⟨l,hlm,hll⟩ := hl
{" "*(indent+4)}obtain ⟨r,hrm,hrr⟩ := hr
{" "*(indent+4)}exact no_internal_two_omissions xs {b} hg ⟨l,hlm,{h1}⟩ ⟨r,hrm,{h2}⟩ {omit if b==prev else 'hh'} {omit if c==prev else 'hh'}
"""
def omit_other(keep,nextsite,tag,kept,indent):
 P=row(keep)['p'];k1,k2=row(keep)['contacts']
 assert [keep//P,nextsite//P] in [[k1,k2],[k2,k1]]
 return f"""{" "*indent}have {tag} : {nextsite} ∉ xs := by
{" "*(indent+2)}intro hx
{" "*(indent+2)}exact clash{P} """+(f"{kept} hx" if keep//P==k1 else f"hx {kept}")+"\n"
centerks=[]
for idx,g in enumerate(groups):
 eds=[edge(t) for t in g];start=eds[0][0];P=row(start)['p']
 close=next(i for i,ed in enumerate(eds[1:],1) if start in ed)
 s+=f"  have attach{idx} : {start} ∈ xs := by\n    by_cases hs : {start} ∈ xs\n    · exact hs\n    · exfalso\n"
 prev=start;omit='hs'
 for i,(n,v) in enumerate(eds[:close+1]):
  keep=v if n==prev else n
  kp=f"cyckept{idx}_{i}";s+=force(keep,prev,omit,kp,6)
  if i==close:
   assert keep==start;s+=f"      exact hs {kp}\n";break
  R=row(keep)['p'];v2=next(x for x in eds[i+1] if x%R==0);omit=f"cycomit{idx}_{i}"
  s+=omit_other(keep,v2,omit,kp,6);prev=v2
 keep=start;kept=f"attach{idx}"
 for i,ed in enumerate(eds[close+1:],close+1):
  R=row(keep)['p'];v2=next(x for x in ed if x%R==0);omit=f"pathomit{idx}_{i}"
  s+=omit_other(keep,v2,omit,kept,2)
  keep=next(x for x in ed if x!=v2);kept=f"pathkept{idx}_{i}"
  s+=force(keep,v2,omit,kept,2)
 assert keep%C==0;centerks.append((keep//C,kept))
cs=[k for k,n in centerks]
s+=conflict(C,[9,12,19]+cs,cs,'center_clash')
s+='  exact center_clash '+' '.join(n for k,n in centerks)+'\n'
s+='#print axioms rank4_wider_box\nend Erdos287\n'
s=s.replace('theorem rank4_wider_box','\n'.join(dict.fromkeys(checks))+'\n\ntheorem rank4_wider_box')
open('RosaRank4Box.lean','w').write(s)
print(len(s),centerks)
