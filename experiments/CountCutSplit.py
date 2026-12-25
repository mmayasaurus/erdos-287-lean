from pathlib import Path
import re,sys
b=int(sys.argv[1]);p=Path(f'../restore/sources/CountCut{b}.lean');s=p.read_text()
header=s[:s.index(f'def cutD{b}')]
body=s[s.index(f'def cutD{b}'):s.index(f'theorem cutCheck{b}')]
pieces=re.split(rf'(?=^def cutT{b}_)',body,flags=re.M)
modules=[]
for i in range(0,len(pieces),5):
 name=f'CountCut{b}Stage{i//5}'
 h=header if i==0 else header.replace('public import CutCountEnvelope','public import '+modules[-1])
 p.with_name(name+'.lean').write_text(h+''.join(pieces[i:i+5])+'\nend Erdos287\n')
 modules.append(name)
p.write_text(header.replace('public import CutCountEnvelope','public import '+modules[-1])+s[s.index(f'theorem cutCheck{b}'):])
print(' '.join(modules+[f'CountCut{b}']))
