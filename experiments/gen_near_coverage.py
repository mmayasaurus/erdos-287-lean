import math,sys
from pathlib import Path
data=[tuple(map(int,x.split(','))) for x in sys.argv[1:]]
s=['module','public import RequestBitset','@[expose] public section','namespace Erdos287','set_option maxHeartbeats 0','set_option maxRecDepth 100000','set_option exponentiation.threshold 1000000']
for p,H,a,b in data:
 lo=(H+1)//2;A=math.lcm(*range(lo,H+1));n=f'hole{p}'
 s += [f'def {n}Free : List Nat := ((List.range\' {lo} {H-lo+1}).filter (fun c=>c != {a} && c != {b})).map (fun c=>{A}/c)',f'def {n}Target : Nat := ({p}-(({A}/{a}+{A}/{b})%{p}))%{p}',f'theorem {n}_exact : bitReach {p} {n}Free = 2^{p}-1-2^{n}Target := by decide +kernel',f'theorem {n}_singleA : (requestBits {p} {A} [{a}] (List.range\' {lo} {H-lo+1})).testBit 0=true := by decide +kernel',f'theorem {n}_singleB : (requestBits {p} {A} [{b}] (List.range\' {lo} {H-lo+1})).testBit 0=true := by decide +kernel',f'theorem {n}_joint : (requestBits {p} {A} [{a},{b}] (List.range\' {lo} {H-lo+1})).testBit 0=false := by decide +kernel',f'#print axioms {n}_exact',f'#print axioms {n}_joint']
s+=['end Erdos287'];Path('OneHoleLarger.lean').write_text('\n'.join(s)+'\n')
