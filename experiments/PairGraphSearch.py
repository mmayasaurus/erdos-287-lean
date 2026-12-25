# Check the strength of sparse 2-site group equations as a separate
# fractional relaxation (not a claim of infeasibility).
for a in [10,20,50,100,200,500]:
 b=int(2.7*a);ds=list(range(a,b+1));n=len(ds)
 groups={}
 for t in range(2*a,4*b+1):
  members=[i for i,d in enumerate(ds) if t%d==0]
  if len(members)==2: groups.setdefault(tuple(members),t)
 adj=[set() for _ in ds]
 for i,j in groups:adj[i].add(j);adj[j].add(i)
 seen=set();sizes=[];odd=0;anchored=0
 for i in range(n):
  if i in seen:continue
  stack=[i];color={i:0};bad=False
  while stack:
   v=stack.pop()
   for u in adj[v]:
    if u not in color:color[u]=1-color[v];stack.append(u)
    elif color[v]==color[u]:bad=True
  seen.update(color);sizes.append(len(color))
  if bad:odd+=len(color)
  if 0 in color or n-1 in color:anchored+=len(color)
 print(a,b,'edges',len(groups),'components',len(sizes),'largest',max(sizes),'odd-cycle sites',odd,'endpoint anchored',anchored,flush=True)
