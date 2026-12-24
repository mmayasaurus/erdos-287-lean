import json,sys
from gmpy2 import mpz,gcd,lcm
from pathlib import Path
d=json.load(open('TemplateMillion63.json'))
Z=list(map(lambda x:mpz(x,16),d['offsets_hex']))
T=mpz(d['shift_hex'],16)
E=[(i,j) for i in range(len(Z)) for j in range(i+1,len(Z))]
D=[Z[j]-Z[i] for i,j in E]
levels=[D]
while len(levels[-1])>1:
 p=levels[-1];levels.append([p[i]*p[i+1] if i+1<len(p) else p[i] for i in range(0,len(p),2)])
R=levels[-1]
for row in reversed(levels[:-1]):R=[R[i//2]%(v*v) for i,v in enumerate(row)]
G=[gcd(d,t//d) for d,t in zip(D,R)]
K=mpz(1)
for g in G:K=lcm(K,g)
r=T%K
print('D',len(D),'global overlap lcm bits',K.bit_length(),'largest G bits',max(g.bit_length() for g in G),'nontrivial G',sum(g!=1 for g in G),flush=True)
assert all((r+Z[i])%g==0 for (i,j),g in zip(E,G))
# Need proof that g_i is gcd(d_i, product of all others). Instead
# provide compact factorizations of common/unique parts with
# pairwise coprimality via product-tree gcd. Each unique remainder
# has no prime in any other modulus. Use exact pairwise gcd tests
# between d_i and d_j instead if batch checker too slow.
out=Path('w203/sources')
def hx(x):return '0x'+format(x,'x')
(out/'Template63Offsets.lean').write_text('module\npublic import TemplateCRTList\n@[expose] public section\nnamespace Erdos287\ndef template63Offsets : List Nat := ['+', '.join(hx(x) for x in Z)+']\ndef template63SharedResidue : Nat := '+hx(r)+'\ndef template63SharedModulus : Nat := '+hx(K)+'\nend Erdos287\n')
print('offset source bytes',(out/'Template63Offsets.lean').stat().st_size)
