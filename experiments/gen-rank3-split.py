import json,math
d=json.load(open('rank3-data.json'));rows=d['rows'];groups=d['groups'];C=1439
lo,hi=14391,40291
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

theorem rank3_wider_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 14391 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 40291)
    (hl : ∃ d ∈ xs, d ≤ 14913) (hr : ∃ d ∈ xs, 39554 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
'''
base=open('RosaBox.lean').read()
cover=base[base.index('  have cover (p a K'):base.index('  have r283 :=')].replace('245','14391').replace('792','40291')
import sympy as sp
proofs=[];done={2}
def cert(N):
 if N in done:return
 fs=[int(f) for f,k in sp.factorint(N-1).items() for _ in range(k)]
 for f in fs:cert(f)
 wit=int(sp.primitive_root(N));chain='PrimeFactors.nil'
 for f in reversed(fs):chain=f'(PrimeFactors.cons {"primeNatTwo" if f==2 else f"rank3Prime{f}"} ({chain}))'
 proofs.append(f'private theorem rank3Prime{N} : IsPrimeNat {N} :=\n  primeNatOfCompact {N} {wit} {N.bit_length()} {fs} (by decide +kernel) (by decide +kernel) {chain} (by decide +kernel) (by decide +kernel) (by decide +kernel)')
 done.add(N)
for row in rows:cert(row['p'])
pre=pre.replace('theorem rank3_wider_box','\n'.join(proofs)+'\n\ntheorem rank3_wider_box')
s=pre+cover
checks=[]
# use Boolean primality finite list, no huge Fin deciders
for r in rows:
 p=r['p'];a,K,A=data(p)
 s+=f'''  have row{p} := confined_row_choices {p} {A} {a} {K} xs rank3Prime{p}.1 rank3Prime{p}.2 hg hp he
    (cover {p} {a} {K} (by decide) (by decide) (by decide)) (by decide +kernel)
'''
# Get omission pins, allow equality of extreme bracket through omission itself when needed.
for r in rows:
 for aux in r['aux']:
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
  h1=f"by omega" if b>14913 else f"by have : l ≠ {b} := fun e => {'hn' if b==n else f'omit{v}'} (e ▸ hlm); omega"
  h2=f"by omega" if c<39554 else f"by have : r ≠ {c} := fun e => {'hn' if c==n else f'omit{v}'} (e ▸ hrm); omega"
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
# Each cycle: assume both center contacts absent; propagate along chain in physical cycle traversal order
# choose first center edge, follow non-center rows until returns to center
def edge(t):return (abs(t),abs(t)+(1 if t>0 else -1))
def row(n):return next(r for r in rows if n%r['p']==0)
centergroups=[]
for idx,g in enumerate(groups):
 eds=[edge(t) for t in g];start=next(n for n in eds[0] if n%C==0);last=next(n for n in eds[-1] if n%C==0)
 centergroups.append([start//C,last//C])
 s+=f"  have cycle{idx} : {start} ∈ xs ∨ {last} ∈ xs := by\n    by_cases hs : {start} ∈ xs\n    · exact Or.inl hs\n    · right\n"
 prev=start;omit='hs'
 for i,(n,v) in enumerate(eds):
  keep=v if n==prev else n
  assert abs(keep-prev)==1
  s+=f"      have kept{idx}_{i} : {keep} ∈ xs := by\n        by_cases hh : {keep} ∈ xs\n        · exact hh\n        · exfalso\n          obtain ⟨l,hlm,hll⟩ := hl\n          obtain ⟨r,hrm,hrr⟩ := hr\n"
  b,c=sorted([keep,prev])
  h1=f"by omega" if b>14913 else f"by have : l ≠ {b} := fun e => {omit if b==prev else 'hh'} (e ▸ hlm); omega"
  h2=f"by omega" if c<39554 else f"by have : r ≠ {c} := fun e => {omit if c==prev else 'hh'} (e ▸ hrm); omega"
  s+=f"          exact no_internal_two_omissions xs {b} hg ⟨l,hlm,{h1}⟩ ⟨r,hrm,{h2}⟩ {omit if b==prev else 'hh'} {omit if c==prev else 'hh'}\n"
  if i==len(eds)-1:
   assert keep==last;s+=f"      exact kept{idx}_{i}\n";break
  P=row(keep)['p'];nextsites=eds[i+1];v2=next(x for x in nextsites if x%P==0);k1,k2=row(keep)['contacts'];assert [keep//P,v2//P] in [[k1,k2],[k2,k1]]
  omit=f'omitcycle{idx}_{i}';s+=f"      have {omit} : {v2} ∉ xs := by\n        intro hx\n        exact clash{P} "+(f"kept{idx}_{i} hx" if keep//P==k1 else f"hx kept{idx}_{i}")+"\n"
  prev=v2
import itertools
for comb in itertools.product(*centergroups):
 s+=conflict(C,[27,24,14]+list(comb),list(comb),'center'+'_'.join(map(str,comb)))
s+='  rcases cycle0 with h0 | h0 <;> rcases cycle1 with h1 | h1 <;> rcases cycle2 with h2 | h2\n'
for comb in itertools.product(*centergroups):s+='  · exact center'+'_'.join(map(str,comb))+' h0 h1 h2\n'
s+='#print axioms rank3_wider_box\nend Erdos287\n'
s=s.replace('theorem rank3_wider_box','\n'.join(dict.fromkeys(checks))+'\n\ntheorem rank3_wider_box')
open('RosaRank3BoxSplit.lean','w').write(s)
print(len(s),centergroups)
