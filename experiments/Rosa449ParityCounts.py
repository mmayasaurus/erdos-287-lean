from collections import Counter
p=449;J=[j for j in range(11,49) if j not in (16,48)]
E=[1]+[0]*(p-1);O=[0]*p
for j in J:
 w=pow(j,-1,p)
 E,O=[E[i]+O[(i-w)%p] for i in range(p)],[O[i]+E[(i-w)%p] for i in range(p)]
print('even',E[187],'odd',O[187],'total',E[187]+O[187], 'peak',max(x+y for x,y in zip(E,O)))
assert E[187]==76522965 and O[187]==76527038
