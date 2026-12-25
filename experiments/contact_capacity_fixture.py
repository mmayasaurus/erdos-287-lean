"""Synthetic contact-capacity demonstration. This is not an actual
prime-row interval or a new Erdos #287 result. Three disjoint rows,
each choosing exactly one of its contact sites, would cover at most
three disjoint contacts. Four contacts form a bicyclic row multigraph.
Every contact endpoint is individually supported, but no joint cover.
"""
from itertools import product
edges=[(0,1),(0,2),(1,2),(1,2)]
choices=[[] for _ in range(3)]
for i,(u,v) in enumerate(edges):
 choices[u].append(2*i);choices[v].append(2*i+1)
valid=[]
for z in product(*choices):
 if all(2*i in z or 2*i+1 in z for i in range(len(edges))):valid.append(z)
print('rows',choices,'joint completions',len(valid),'individual endpoint support',all(choices))
