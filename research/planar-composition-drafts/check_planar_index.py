from itertools import product
from random import Random
from collections import Counter
D=tuple((i,j) for i,j in product((-1,0,1),repeat=2) if i or j)
data=[(0,0),(0,2),(1,3),(2,3),(3,0),(3,3),(4,1),(4,2),(4,3)]
ob=[[(0,8),(0,9),(1,7),(1,9),(2,8)],[(0,8),(0,9),(1,7),(1,10),(2,7),(2,9),(3,8)]]
trigger=[[(8,8),(8,9),(8,10),(9,8),(9,11),(10,8),(11,8),(12,9),(12,11)],[(8,9),(9,8),(9,9),(9,10),(10,8),(10,10),(10,11),(11,9),(11,10),(11,11),(12,9),(12,10)]]
def shift(points,i,j):return {(x+i,y+j) for x,y in points}
def evolution(p,high):
    nc=Counter((x+dx,y+dy) for x,y in p for dx,dy in D)
    return {z for z,n in nc.items() if n==3 or n==2 and z in p or high and n==6 and z not in p}
def check(high,H,K,choices,aj,ak,extra):
    A=set()
    for j,k in choices:
        A |= shift(data,(-5 if high else -8)-24*k,1+16*j)
    B=shift(ob[high],0,1+16*aj) | shift(trigger[high],24*ak,1+16*aj)
    assert all(x<0 for x,y in A) and all(x>=0 for x,y in B)
    p=A|B
    for t in range(48*K+extra):
        p=evolution(p,high)
    assert ((0,10+16*aj) in p)==((aj,ak) in choices),(high,H,K,choices,aj,ak,extra)
    return len(p)
rng=Random(140326)
cases=0
for hi in (0,1):
  for mask in range(16):
    for a in range(4):
      check(hi,1,4,{(0,i) for i in range(4) if mask>>i&1},0,a,mask%5)
      cases+=1
  for _ in range(24):
    H,K=rng.randrange(1,5),rng.randrange(1,8)
    check(hi,H,K,{(j,k) for j in range(H) for k in range(K) if rng.randrange(2)},rng.randrange(H),rng.randrange(K),rng.randrange(20))
    cases+=1
print(cases,'independent sparse infinite-plane cases passed for both rules')
