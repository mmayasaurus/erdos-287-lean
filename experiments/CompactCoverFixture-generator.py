import math,itertools
a,M=350,1600
def isp(p):return p>1 and all(p%d for d in range(2,math.isqrt(p)+1))
def bud(m):
 L=math.lcm(*range(1,m+1));return sum(L//i for i in range(1,m+1))
P=[p for p in range(2,M+1) if isp(p) and bud(M//p)<p]
from collections import defaultdict
G=defaultdict(dict)
for x in range(a,M):
 for p in P:
  if x%p:continue
  for q in P:
   if (x+1)%q==0 and p!=q:
    G[p][q]=(p,q,x);G[q][p]=(p,q,x)
C=[]; seen=set()
for p in G:
 if p in seen:continue
 st=[p]; c=set()
 while st:
  q=st.pop()
  if q in seen:continue
  seen.add(q);c.add(q);st.extend(G[q])
 C.append(c)
C.sort(key=len,reverse=True)
print('components',len(C),'sizes',[len(c) for c in C])
for c in C[:15]: print(sorted(c),[G[p][q] for p in c for q in G[p] if p<q])
cost=1; match=1; selections=[]
for c in C:
 v=sorted(c); e=[(p,q) for p in c for q in G[p] if p<q]
 co=min((math.prod(s),s) for k in range(len(v)+1) for s in itertools.combinations(v,k) if all(p in s or q in s for p,q in e))
 cost*=co[0]
 print('cover',len(c),co)
print('total',cost)
def best_match(v):
 if not v:return (1,[])
 p,*rest=v; b=best_match(rest)
 for q in rest:
  if q in G[p]:
   w,wes=best_match([r for r in rest if r!=q]); z=w*min(p,q)
   if z>b[0]:b=(z,wes+[G[p][q]])
 return b
for c in C:
 v=sorted(c); e=[(p,q) for p in c for q in G[p] if p<q]
 co=min((math.prod(s),s) for k in range(len(v)+1) for s in itertools.combinations(v,k) if all(p in s or q in s for p,q in e))
 m,me=best_match(v)
 if co[0]>m:print('strict!',v,co,m,me)
# Produce component fixture using vertex powersets and explicit edge certificates.
with open('restore/sources/CompactCoverFixture.lean','w') as f:
 def w(s): f.write(s+'\n')
 def l(xs):return '['+', '.join(map(str,xs))+']'
 w('import CompactCoverProduct\nopen scoped BigOperators\nnamespace Erdos287.CompactPole\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000')
 n=len(C)
 V=[sorted(c) for c in C]
 E=[[G[p][q] for p in sorted(c) for q in sorted(G[p]) if p<q] for c in C]
 B=[min(math.prod(s) for k in range(len(v)+1) for s in itertools.combinations(v,k) if all(p in s or q in s for p,q,x in e)) for v,e in zip(V,E)]
 def ll(xs):return '['+', '.join(xs)+']'
 w('def cvV (i:ℕ) : Finset ℕ := ((('+ll([l(v) for v in V])+') : List (List ℕ))[i]?.getD []).toFinset')
 w('def cvE (i:ℕ) : List (ℕ × ℕ × ℕ) := (('+ll([ll([f'({p},{q},{x})' for p,q,x in e]) for e in E])+') : List (List (ℕ × ℕ × ℕ)))[i]?.getD []')
 w('def cvB (i:ℕ) : ℕ := (('+l(B)+') : List ℕ)[i]?.getD 0')
 w('def cvI : Finset ℕ := Finset.range '+str(n))
 w('def cvPairs (i:ℕ) : List (ℕ×ℕ) := (cvE i).map fun e=> (e.1,e.2.1)')
 w('def cvOK (i:ℕ) (C:Finset ℕ) : Bool := decide ((∀ e∈cvPairs i,e.1∈C ∨ e.2∈C) → cvB i≤∏ p∈C,p)')
 w('theorem cvRows (i:ℕ) (hi:i∈cvI) : ∀ e∈cvE i, e.1.Prime ∧ e.2.1.Prime ∧ e.1∈cvV i ∧ e.2.1∈cvV i ∧ 350≤e.2.2 ∧ e.2.2<1600 ∧ e.1∣e.2.2 ∧ e.2.1∣e.2.2+1 ∧ poleBudget (1600/e.1)<e.1 ∧ poleBudget (1600/e.2.1)<e.2.1 := by\n  have h:i<35:=Finset.mem_range.mp hi\n  interval_cases i <;> decide +kernel')
 w('theorem cvPrime (i:ℕ) (hi:i∈cvI) : ∀ p∈cvV i,p.Prime := by\n  have h:i<35:=Finset.mem_range.mp hi\n  interval_cases i <;> decide +kernel')
 w('def cvSep (i j:ℕ) : Bool := decide (i=j ∨ Disjoint (cvV i) (cvV j))')
 for i in range(n):w(f'theorem cvSep{i} : (List.range 35).all (cvSep {i})=true := by decide +kernel')
 w('theorem cvSepRow (i:ℕ) (h:i<35) : (List.range 35).all (cvSep i)=true := by\n  interval_cases i\n'+'\n'.join(f'  · exact cvSep{i}' for i in range(n)))
 w('theorem cvDisjoint : (↑cvI:Set ℕ).PairwiseDisjoint cvV := by\n  intro i hi j hj hij\n  have h := List.all_eq_true.mp (cvSepRow i (Finset.mem_range.mp hi)) j (List.mem_range.mpr (Finset.mem_range.mp hj))\n  have hh : i=j ∨ Disjoint (cvV i) (cvV j):=of_decide_eq_true h\n  exact hh.resolve_left hij')
 for i in range(n):
  w(f'theorem cvBound{i} : ∀ C∈(cvV {i}).powerset, cvOK {i} C=true := by decide +kernel')
 w('theorem cvBound (i:ℕ) (h:i<35) : ∀ C∈(cvV i).powerset, cvOK i C=true := by\n  interval_cases i\n'+'\n'.join(f'  · exact cvBound{i}' for i in range(n)))
 w('theorem cvRequired (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) (i:ℕ) (hi:i∈cvI) : ∀ e∈cvPairs i,e.1∣(gridMass S).den ∨ e.2∣(gridMass S).den := by\n  intro e he\n  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he\n  obtain ⟨hp,hq,_,_,h1,h2,h3,h4,h5,h6⟩:=cvRows i hi f hf\n  refine grid_contact_prime_factor S 350 1600 f.1 f.2.1 (1600/f.1) (1600/f.2.1) f.2.2 hp hq le_rfl le_rfl h5 h6 ?_ hg h1 h2 h3 h4\n  intro d hd\n  have hh:=Finset.mem_Icc.mp (hS hd)\n  omega')
 w('theorem cvCombined (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) : (∏ i∈cvI,cvB i)≤(gridMass S).den := by\n  apply grouped_contact_bound cvI cvV cvB _ (gridMass S).den_pos cvPrime cvDisjoint\n  intro i hi\n  let D:=(gridMass S).den\n  let C:=(cvV i).filter (fun p=>p∣D)\n  have hC:C∈(cvV i).powerset:=Finset.mem_powerset.mpr (Finset.filter_subset _ _)\n  have hcheck:=cvBound i (Finset.mem_range.mp hi) C hC\n  have hh:(∀ e∈cvPairs i,e.1∈C ∨ e.2∈C) → cvB i≤∏ p∈C,p:=of_decide_eq_true hcheck\n  apply hh\n  intro e he\n  obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he\n  obtain ⟨_,_,hp,hq,_,_,_,_,_,_⟩:=cvRows i hi f hf\n  rcases cvRequired S hS hg i hi (f.1,f.2.1) (List.mem_map.mpr ⟨f,hf,rfl⟩) with hd|hd\n  · exact Or.inl (Finset.mem_filter.mpr ⟨hp,hd⟩)\n  · exact Or.inr (Finset.mem_filter.mpr ⟨hq,hd⟩)')
 w(f'theorem cvNumeric (S:Finset ℕ) (hS:S⊆Finset.Icc 350 1600) (hg:compactGapSafe S 350 1600) : {math.prod(B)}≤(gridMass S).den := by\n  have h:(∏ i∈cvI,cvB i)={math.prod(B)}:=by decide +kernel\n  rw [← h]\n  exact cvCombined S hS hg\n#print axioms cvNumeric\nend Erdos287.CompactPole')
