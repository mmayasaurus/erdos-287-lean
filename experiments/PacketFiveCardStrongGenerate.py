from pathlib import Path
from fractions import Fraction as F
rows=[(59,4,9,[5,6,8]),(67,3,8,[4,5,7,8]),(71,3,8,[3,5,7]),(73,3,8,[6,7,8]),(83,3,7,[4,5,7])]
S={p*j for p,lo,hi,P in rows for j in P};Z={269,538,331,353,512};zp={}
for p,lo,hi,P in rows:
 for j in range(lo,hi+1):
  if j not in P:Z.add(p*j);zp[p*j]=(p,j,P)
R=S|{d+e for d in Z for e in [-1,1] if 196<=d+e<=587}|{196,587}
E=[];d=196
while d<587:
 if d in R or d+1 in R:d+=1
 else:E.append(d);d+=2
s='''module
public import PacketFiveCardinality
public import UniformPatternOmission
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
'''
s+=f'def strongForcedSites : List Nat := {sorted(R)}\ndef strongGapEdges : List Nat := {E}\n'
s+='''
theorem strong_forced_sites (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) :
    ∀ d∈strongForcedSites,d∈xs := by
  have hf := five_packet_sites_forced xs hg hpos he hlo hhi
    ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩
'''
for p,lo,hi,P in rows:s+=f'  have hp{p} := row{p}_five_pattern xs hg hpos he hlo hhi\n'
for d,(p,j,P) in zp.items():s+=f'  have hz{d} : {d}∉xs := pattern_family_omission xs {p} {j} [[],{P}] (by decide) hp{p} (by decide +kernel)\n'
for p,t,A,K,vals in [(269,0,2,2,[269,538]),(331,0,1,1,[331]),(353,0,1,1,[353]),(2,8,1,1,[512])]:
 s+=f'''  have ha{p} := absent_of_bounded_multiples {p} {t} {A} {K} xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime {p})).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
'''
 for d in vals:s+=f'  have hz{d} : {d}∉xs := fun h=>ha{p} _ h (by decide)\n'
for d in sorted(R):
 if d==196:s+='  have hs196 := hl\n'
 elif d==587:s+='  have hs587 := hr\n'
 elif d in S:s+=f'  have hs{d} : {d}∈xs := hf {d} (by decide)\n'
 elif d+1 in Z:s+=f'  have hs{d} := (interior_pair_present xs {d} hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz{d+1}\n'
 else:s+=f'  have hs{d} : {d}∈xs := (interior_pair_present xs {d-1} hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz{d-1}\n'
s+='  intro d hd\n  simp [strongForcedSites] at hd\n  rcases hd with '+'|'.join(['rfl']*len(R))+' <;> assumption\n'
s+=f'''
theorem strong_five_packet_cardinality (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) : {len(R)+len(E)}≤xs.length := by
  have hsites := strong_forced_sites xs hg hpos he hlo hhi hl hr
  have hcard := gap_disjoint_edge_card xs strongForcedSites strongGapEdges
    (smallGaps_nodup _ hg) (by decide +kernel) (by decide +kernel) hsites
    (by intro n hn
        have he : 196≤n ∧ n+1≤587 := (show ∀ n∈strongGapEdges,196≤n ∧ n+1≤587 by decide +kernel) n hn
        exact interior_pair_present xs n hg ⟨196,hl,he.1⟩ ⟨587,hr,he.2⟩)
    (by decide +kernel) (by decide +kernel)
  exact hcard
#print axioms strong_forced_sites
#print axioms strong_five_packet_cardinality
end Erdos287
'''
Path('PacketFiveCardStrong.lean').write_text(s)
print('sites',len(R),'edges',len(E),'lower',len(R)+len(E))
