from sympy import primerange
for M in [1000,10000,100000]:
 a=M//3
 P=list(primerange(int(M**.5)+1,M+1))
 R=[p for p in P if (M//p)-(a-1)//p>=2]
 row={}
 for p in R:
  for d in range((a+p-1)//p*p,M+1,p):row[d]=p
 edges=set(tuple(sorted((row[d],row[d+1]))) for d in row if d+1 in row and row[d]!=row[d+1])
 adj={p:set() for p in R}
 for p,q in edges:adj[p].add(q);adj[q].add(p)
 visited=set();sizes=[]
 for p in R:
  if p in visited:continue
  stack=[p];visited.add(p);n=0
  while stack:
   v=stack.pop();n+=1
   for u in adj[v]-visited:visited.add(u);stack.append(u)
  sizes.append(n)
 print(M,'rows',len(R),'edges',len(edges),'components',len(sizes),'largest',max(sizes,default=0))
