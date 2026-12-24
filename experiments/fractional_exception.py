# Half-integral fractional matching: LP on the candidate-prime graph.
# Rounding is only a proposal; the integer capacity checks below are exact.
from sympy import primerange
from math import log
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
for M in (10**4,10**5,10**6,10**7):
 B=max(4,int(log(M)*log(log(M))/3))
 lo=max(2,M//2); ps=list(primerange((M+B-1)//B,2*M//B+1))
 labels={}
 for p in ps:
  for n in range(((lo+p-1)//p)*p,M+1,p):labels.setdefault(n,p)
 edges=sorted({tuple(sorted((p,labels[n+1]))) for n,p in labels.items() if n+1 in labels and p!=labels[n+1]})
 V=sorted({p for e in edges for p in e})
 idx={p:i for i,p in enumerate(V)}
 rows=[idx[p] for e in edges for p in e]
 A=coo_matrix((np.ones(len(rows)),(rows,np.repeat(np.arange(len(edges)),2))),shape=(len(V),len(edges))).tocsr()
 out=linprog(-np.ones(len(edges)),A_ub=A,b_ub=np.ones(len(V)),bounds=(0,1),method='highs')
 assert out.success
 w=np.rint(out.x*2).astype(int); assert np.all(w>=0)
 cap={p:0 for p in V}
 for (p,q),v in zip(edges,w):
  cap[p]+=int(v);cap[q]+=int(v)
 assert max(cap.values(),default=0)<=2
 used=set(); greedy=0
 for p,q in edges:
  if p not in used and q not in used:used.update((p,q));greedy+=1
 print(M,'B',B,'edges',len(edges),'greedy',greedy,'capacity2_weight',w.sum(),'bad_budget',(int(w.sum())-1)//2,'half_edges',sum(w==1),flush=True)
 if M==10**7: print("half_weight_edges",[(p,q) for (p,q),v in zip(edges,w) if v==1],flush=True)
