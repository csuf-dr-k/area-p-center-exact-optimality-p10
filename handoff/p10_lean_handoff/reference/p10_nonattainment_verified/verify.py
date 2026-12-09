#!/usr/bin/env python3
"""Independent standard-library-only verifier of a completed witness set.
No NumPy, floating point, or imports from discovery. Exit 0 only on infeasibility.
"""
from fractions import Fraction
from math import isqrt
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import argparse,hashlib,sys
from multiprocessing import get_context
from cpu_config import workers
sys.setrecursionlimit(10000)
D=1_000_000; R=218_240; SCALE=1_000_000_000
RR=(R+3)**2
A=[(D*i//2,D*j//2) for i in range(3) for j in range(3)]
PROFILES=((29999,29999,44999),(19999,29999,57999),(14999,19999,74999),
          (19999,44999,39999),(39999,19999,42999),(44999,14999,44999),
          (9999,34999,64999),(24999,29999,51999),(34999,34999,29999))
def require(x,msg):
    if not x:raise ValueError(msg)

def boxes():
    result=[]
    for o,t,m in PROFILES:
        x=Fraction(o+1,D); y=Fraction(t,D); z=Fraction(m+1,D)
        d=Fraction(1,3)-2*x; q=Fraction(1,3)-x-z-Fraction(11,50)
        require(d>0 and q>0 and q*q*d*d>4*y*y*(Fraction(11,50)**2-d*d/4),'invalid tolerance profile')
        H=[]
        for i,j in [(i,j) for i in range(3) for j in range(3)]:
            if j==1:
                u=(0,666667,D)[i];H.append((u-m,u+m,0,D))
            else:
                u=(166667,500000,833333)[i];v=140883 if j==0 else 859117
                H.append((u-o,u+o,v-t,v+t))
        H.append((333333-m,333333+m,0,D))
        V=[(H[3*j+i][2],H[3*j+i][3],H[3*j+i][0],H[3*j+i][1]) for i in range(3) for j in range(3)]
        V.append((H[9][2],H[9][3],H[9][0],H[9][1]))
        result.extend([H,V])
    return result

def candidates(P,B):
    X={0,D,R,D//2};Y=set(X)
    for layout in B:
        for lo,hi,bot,top in layout:
            X.update(v for v in (lo,hi) if 0<v<D);Y.update(v for v in (bot,top) if 0<v<D)
    C={(x,y) for x in X for y in Y}
    for x,y in P:
        C.update(((x,y),(x+R,y),(x-R,y),(x,y+R),(x,y-R)))
        for a in X:
            e=R*R-(a-x)**2
            if e>=0:
                t=isqrt(e);C.add((a,y+t));C.add((a,y-t))
        for a in Y:
            e=R*R-(a-y)**2
            if e>=0:
                t=isqrt(e);C.add((x+t,a));C.add((x-t,a))
    for (x,y),(u,v) in combinations(P,2):
        dx=u-x;dy=v-y;L=dx*dx+dy*dy
        if L>4*R*R:continue
        k=isqrt(((4*R*R-L)*SCALE*SCALE)//L)
        C.add((((x+u)*SCALE-dy*k)//(2*SCALE),((y+v)*SCALE+dx*k)//(2*SCALE)))
        C.add((((x+u)*SCALE+dy*k)//(2*SCALE),((y+v)*SCALE-dx*k)//(2*SCALE)))
    return sorted((x,y) for x,y in C if -2<=x<=D+2 and -2<=y<=D+2)

def enumerate_masks(P,B):
    global _VC, _VP, _VB
    _VC=candidates(P,B); _VP=P; _VB=B
    jobs=[(a,min(a+2048,len(_VC))) for a in range(0,len(_VC),2048)]
    M=[set() for _ in range(10)]
    count=min(workers(),max(1,len(jobs)))
    print('verification CPU workers:',count,flush=True)
    if count==1:
        for part in map(_verify_chunk,jobs):
            for i,v in enumerate(part): M[i].update(v)
        domains=list(map(_verify_prune,M))
    else:
        with get_context('fork').Pool(count) as pool:
            for part in pool.imap(_verify_chunk,jobs,chunksize=1):
                for i,v in enumerate(part): M[i].update(v)
            domains=pool.map(_verify_prune,M,chunksize=1)
    print('candidate centers:',len(_VC),'group sizes:',[len(x) for x in domains],flush=True)
    return tuple(domains)


def _verify_chunk(job):
    P=_VP; B=_VB; n=len(P); M=[set() for _ in range(10)]
    for x,y in _VC[job[0]:job[1]]:
        groups=[i for i,(a,b) in enumerate(A) if (x-a)**2+(y-b)**2<=RR]
        if R-2<=x<=D//2+2 and R-2<=y<=D//2+2:groups.append(9)
        if not groups:continue
        mask=0
        for j,(a,b) in enumerate(P):
            if (x-a)**2+(y-b)**2<=RR:mask|=1<<j
        for i in groups:
            v=mask
            for k,layout in enumerate(B):
                lo,hi,bot,top=layout[i]
                if ((0<lo<D and x<=lo+2) or (0<hi<D and x>=hi-2) or
                    (0<bot<D and y<=bot+2) or (0<top<D and y>=top-2)):
                    v|=1<<(n+k)
            M[i].add(v)
    return M


def _verify_prune(S):
    keep=[]
    for m in sorted(S,key=lambda a:(-a.bit_count(),a)):
        if not any(m&v==m for v in keep):keep.append(m)
    return tuple(keep)

def check(M,n):
    # Exact CSP: each requirement needs at least one group's selected mask.
    # Represent each group's domain as a bitset of its possible masks.
    SUP=[]
    for group in M:
        ss=[0]*n
        for k,mask in enumerate(group):
            b=mask
            while b:
                low=b&-b;b-=low;ss[low.bit_length()-1]|=1<<k
        SUP.append(ss)
    nodes=0
    @lru_cache(maxsize=20000)
    def rec(dom):
        nonlocal nodes
        nodes+=1
        if nodes%10000==0:print('verify nodes:',nodes,flush=True)
        dom=list(dom)
        while True:
            if not all(dom):return False
            forced={};best=None;score=None
            sizes=[d.bit_count() for d in dom]
            for j in range(n):
                opts=[];guaranteed=False
                for i,d in enumerate(dom):
                    c=d&SUP[i][j]
                    if c==d:guaranteed=True;break
                    if c:opts.append((i,c))
                if guaranteed:continue
                if not opts:return False
                if len(opts)==1:
                    i,c=opts[0];forced[i]=forced.get(i,dom[i])&c
                elif not forced:
                    s=(len(opts),sum(1000000*c.bit_count()//sizes[i] for i,c in opts))
                    if score is None or s<score:score=s;best=opts
            if forced:
                for i,c in forced.items():dom[i]=c
                continue
            if best is None:return True
            for i,c in best:
                nxt=dom.copy();nxt[i]=c
                if rec(tuple(nxt)):return True
            return False
    ans=rec(tuple((1<<len(g))-1 for g in M));return ans,nodes
def main():
    ap=argparse.ArgumentParser();ap.add_argument('witness');a=ap.parse_args()
    require(4*R<D and (18*R+3*D)**2>48*D*D and R*50<11*D,'invalid radius')
    raw=Path(a.witness).read_bytes();P=sorted(set(tuple(map(int,l.split())) for l in raw.decode().splitlines() if l.strip()))
    require(all(a in P for a in A) and all(0<=x<=D and 0<=y<=D for x,y in P),'invalid witness')
    B=boxes();print('witness SHA256:',hashlib.sha256(raw).hexdigest(),'points:',len(P),'profiles:',len(B),flush=True)
    M=enumerate_masks(P,B);ans,nodes=check(M,len(P)+len(B));print('feasible:',ans,'nodes:',nodes,flush=True)
    if ans:print('NOT CERTIFIED: relaxation feasible',flush=True);raise SystemExit(2)
    print('PASS: complement of all certified neighborhoods excluded in reduced quadrant.')
if __name__=='__main__':main()
