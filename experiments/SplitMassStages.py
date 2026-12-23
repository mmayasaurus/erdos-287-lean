from pathlib import Path
import sys,re
p,k=map(int,sys.argv[1:3]); src=Path(f'MassStaged{p}_{k}.lean').read_text()
start=src.index(f'def m{p}T0')
blocks=re.split(r'(?=^def m'+str(p)+r'T\d+\s*:)',src[start:],flags=re.M)[1:] if False else re.split(r'(?=^def m'+str(p)+r'T\d+\s*:)',src[start:],flags=re.M)
blocks=[b for b in blocks if b.strip()]
assert len(blocks)==k+1
for i,b in enumerate(blocks):
 name=f'MassStage{p}_{i}'
 prior='MassDPStaged' if i==0 else f'MassStage{p}_{i-1}'
 b=b.split('#print axioms')[0]
 Path(name+'.lean').write_text(f'module\npublic import {prior}\n@[expose] public section\nnamespace Erdos287\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+b+f'\n#print axioms m{p}E{i}\nend Erdos287\n')
