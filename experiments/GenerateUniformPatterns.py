from pathlib import Path
import json
hits=json.load(open('UniquePatternsScan.json'));keep=[];seen=set()
# diverse highest-loss primes; all rows <=12 sites, 4096 choices.
for loss,p,a,b,pat,D,U in hits:
 if p in seen:continue
 keep.append((p,a,b,pat,D,U));seen.add(p)
 if len(keep)>=24:break
head='module\npublic import UniformPatternFamily\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'
for i in range(0,len(keep),4):
 s=head
 for p,a,b,pat,D,U in keep[i:i+4]:
  n=b-a+1
  s+=f"""theorem unique{p}Certificate : ∀ ks∈choices (List.range' {a} {n}),
    (ks.map (fun c=>{D}/c)).sum%{p}=0 → ks∈[[],{pat}] := by decide +kernel
theorem unique{p}AllPowers (xs : List Nat) (t : Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,{a}*{p}^(t+1)≤d) (hhi : ∀ d∈xs,d<{b+1}*{p}^(t+1)) :
    quotientRow xs ({p}^(t+1))∈[[],{pat}] :=
  uniform_row_patterns xs {p} t {a} {n} {D} [[],{pat}]
    (by decide) (by decide +kernel) unique{p}Certificate hg hpos he hlo hhi
#print axioms unique{p}AllPowers
"""
 Path(f'UniformPatternBatch{i//4}.lean').write_text(s+'end Erdos287\n')
Path('UniformPatternSelected.json').write_text(json.dumps(keep))
print(keep)
