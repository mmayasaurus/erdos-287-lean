from ConditionalRowPairSearch import getrow,forced
from sympy import primerange
from math import isqrt,lcm
import subprocess
a,b=292,843
R={p:r for p in primerange(isqrt(b)+1,b+1) if(r:=getrow(p,a,b))}
mods=[]
for p,(js,U) in R.items():
 name=f'Compact{p}_{js[0]}_{js[-1]}'
 mods.append(name)
 if p!=31:subprocess.run(['python','ConditionalRowCompactStages.py',str(p),str(js[0]),str(js[-1])],check=True)
open('Compact292Modules.txt','w').write('\n'.join(mods)+'\n')
