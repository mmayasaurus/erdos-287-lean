exec(open('CompactPacketFixture-search.py').read().split('# first look')[0])
# triples with contradiction after propagation (excluding any plain pair contact or endpoint hole)
for p,(e,ss,ms) in rows.items():
 if len(ms)<2:continue
 cand=[q for q in rows if q!=p and any(x-1 in ban[q] or x+1 in ban[q] for x in ss)]
 for q,r in itertools.combinations(cand,2):
  if conflict([p,q]) or conflict([p,r]) or conflict([q,r]):continue
  h=conflict([p,q,r])
  if h and any(x[0] in ('yes','no') for x in h):
   print('MIXED',p,q,r,rows[p],rows[q],rows[r],h);raise SystemExit
print('none')
# all possible triple combinations on direct interactions, with real row propagation
adj={p:{q for q,(f,tt,nn) in rows.items() if q!=p and any(x+1 in tt or x-1 in tt or x in tt for x in ss)} for p,(e,ss,ms) in rows.items() if len(ms)>1}
for p in adj:
 for q in adj[p]:
  if q not in adj:continue
  for r in (adj[p]|adj[q])-{p,q}:
   if conflict([p,q]) or conflict([p,r]) or conflict([q,r]):continue
   h=conflict([p,q,r])
   if h and any(x[0] in ('yes','no') for x in h):
    print('MIXED2',p,q,r,rows[p],rows[q],rows[r],h);raise SystemExit
print('none2')
for p in adj:
 for q in adj[p]:
  if q not in adj:continue
  for r,t in itertools.combinations((adj[p]|adj[q])-{p,q},2):
   ps=[p,q,r,t]
   if any(conflict(s) for s in itertools.combinations(ps,2)):continue
   if any(conflict(s) for s in itertools.combinations(ps,3)):continue
   h=conflict(ps)
   if h and any(x[0] in ('yes','no') for x in h):
    print('MIXED4',ps,[rows[v] for v in ps],h);raise SystemExit
print('none4')
