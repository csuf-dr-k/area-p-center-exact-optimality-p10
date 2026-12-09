#!/usr/bin/env python3
"""Exact integer certificate for p=10 with an extra disk in the side rectangle.
All input coordinates use units 1/1000000. No floating-point operations.
"""
from math import isqrt
from itertools import combinations
from functools import lru_cache
from pathlib import Path

D=10**6
R=218240
K=10**9
P=[tuple(map(int,l.split())) for l in (Path(__file__).parent/'witness.txt').read_text().splitlines() if l.strip()]
A=[(i*D//2,j*D//2) for i in range(3) for j in range(3)]
assert len(set(P))==len(P) and all(a in P for a in A)
assert all(0<=x<=D and 0<=y<=D for x,y in P)
# R > (4 sqrt(3)-3)/18: (18R+3D)^2 > 48D^2.
assert (18*R+3*D)**2>48*D**2 and 4*R<D
C=set(P)
for x,y in P:
    C.update([(x+R,y),(x-R,y),(x,y+R),(x,y-R)])
# Circle-circle intersections, rounded down using a rational lower bound
# to the square root. Each coordinate is within 2 integer units of exact.
for (x,y),(u,v) in combinations(P,2):
    dx,dy=u-x,v-y
    L=dx*dx+dy*dy
    T=4*R*R-L
    if T<0: continue
    k=isqrt((T*K*K)//L)
    for sign in (-1,1):
        C.add((((x+u)*K-sign*dy*k)//(2*K),
               ((y+v)*K+sign*dx*k)//(2*K)))
# For the extra disk, add intersections with [0,R] x [R,D/2].
for x,y in P:
    for t in (0,R):
        q=R*R-(x-t)**2
        if q>=0:
            h=isqrt(q)
            C.update([(t,y+h),(t,y-h)])
    for t in (R,D//2):
        q=R*R-(y-t)**2
        if q>=0:
            h=isqrt(q)
            C.update([(x+h,t),(x-h,t)])
C.update([(0,R),(0,D//2),(R,R),(R,D//2)])
# Any true radius-R disk pattern is contained in a generated mask,
# since center approximation error is < 2 sqrt(2) < 3 units.
RR=(R+3)**2
M=[set() for _ in range(10)]
for x,y in C:
    groups=[i for i,(u,v) in enumerate(A) if (x-u)**2+(y-v)**2<=RR]
    if -2<=x<=R+2 and R-2<=y<=D//2+2: groups.append(9)
    if not groups: continue
    mask=sum(1<<j for j,(u,v) in enumerate(P) if (x-u)**2+(y-v)**2<=RR)
    for i in groups:M[i].add(mask)
# Remove dominated masks within each group.
for i,S in enumerate(M):
    T=[]
    for x in sorted(S,key=lambda v:(-v.bit_count(),v)):
        if not any(x&y==x for y in T): T.append(x)
    M[i]=tuple(T)
print('points:',len(P),'candidate centers:',len(C),'group sizes:',list(map(len,M)),flush=True)
FULL=(1<<len(P))-1
# Constraint propagation on ten finite domains of possible coverage masks.
# A branch commits a demand point to one of the groups able to cover it.
SUP=[]
for ms in M:
    support=[0]*len(P)
    for k,m in enumerate(ms):
        b=m
        while b:
            low=b&-b; support[low.bit_length()-1]|=1<<k;b-=low
    SUP.append(support)
@lru_cache(None)
def bounds(i,domain):
    union=0; inter=FULL
    b=domain
    while b:
        low=b&-b;b-=low
        m=M[i][low.bit_length()-1];union|=m;inter&=m
    return union,inter
nodes=0
@lru_cache(maxsize=500000)
def feasible(domains):
    global nodes
    nodes+=1
    if nodes%100000==0: print('nodes',nodes,flush=True)
    domains=list(domains)
    while True:
        if not all(domains):return False
        ub=[];covered=0
        for i,d in enumerate(domains):
            u,l=bounds(i,d);ub.append(u);covered|=l
        todo=FULL&~covered
        if not todo:return True
        # Points available from exactly one group must be assigned to it.
        seen=0;multiple=0
        for u in ub:
            multiple|=seen&u;seen|=u
        if todo&~seen:return False
        mandatory=todo&~multiple
        if not mandatory:break
        for i,u in enumerate(ub):
            b=mandatory&u
            while b:
                low=b&-b;b-=low
                domains[i]&=SUP[i][low.bit_length()-1]
    # Branch on an uncovered point with minimal aggregate support.
    best=None;score=None
    b=todo
    while b:
        low=b&-b;b-=low;j=low.bit_length()-1
        choices=[(i,d&SUP[i][j]) for i,d in enumerate(domains) if d&SUP[i][j]]
        # Prefer few groups and strong domain reduction.
        sc=(len(choices),sum((1000000*d.bit_count())//domains[i].bit_count() for i,d in choices))
        if score is None or sc<score:score=sc;best=choices
    for i,d in best:
        nxt=list(domains);nxt[i]=d
        if feasible(tuple(nxt)):return True
    return False
answer=feasible(tuple((1<<len(m))-1 for m in M))
print('feasible:',answer,'nodes:',nodes,'cache:',feasible.cache_info(),flush=True)
assert not answer, 'Conservative relaxation remains feasible.'
print('PASS: side rectangle excluded at radius 218240/1000000.')
