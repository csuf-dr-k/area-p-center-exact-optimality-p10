#!/usr/bin/env python3
from math import isqrt
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import argparse,time,sys
from multiprocessing import get_context
from cpu_config import workers
import numpy as np
sys.setrecursionlimit(10000)
D=10**6; R=218240; K=10**9; RR=(R+3)**2
A=[(i*D//2,j*D//2) for i in range(3) for j in range(3)]
from fractions import Fraction as F
# (outer horizontal half-width, outer vertical half-width, middle horizontal half-width), scaled.
PROFILES=[(29999,29999,44999),(19999,29999,57999),(14999,19999,74999),
          (19999,44999,39999),(39999,19999,42999),(44999,14999,44999),
          (9999,34999,64999),(24999,29999,51999),(34999,34999,29999)]
def interval(c,t):return (c-t,c+t)
def horizontal(o,t,m):
    # Use a conservative 1 scaled unit for rounding x targets.
    x=F(o+1,D); y=F(t,D); z=F(m+1,D)
    d=F(1,3)-2*x; q=F(1,3)-x-z-F(11,50)
    assert d>0 and q>0 and q*q*d*d > 4*y*y*(F(11,50)**2-d*d/4)
    b=[]
    for i in range(3):
        for j in range(3):
            if j!=1:b.append((*interval([166667,500000,833333][i],o),*interval(140883 if j==0 else 859117,t)))
            else:b.append((*interval([0,666667,D][i],m),None,None))
    return b+[(*interval(333333,m),None,None)]
H=[horizontal(*p) for p in PROFILES]
B=H+[[h[3*j+i][2:]+h[3*j+i][:2] for i in range(3) for j in range(3)]+[h[9][2:]+h[9][:2]] for h in H]
B=[[tuple(v if v is not None and 0<v<D else None for v in box) for box in h] for h in B]
# Extra center restricted to [R,D/2]^2 by earlier boundary certificate and reflection.
X=sorted({0,R,D//2,D}|{v for h in B for b in h for v in b[:2] if v is not None})
Y=sorted({0,R,D//2,D}|{v for h in B for b in h for v in b[2:] if v is not None})
assert 4*R<D and (18*R+3*D)**2>48*D**2

def enumerate_masks(P):
    n=len(P); C=set(P)
    for x,y in P:
        C.update([(x+R,y),(x-R,y),(x,y+R),(x,y-R)])
        for t in X:
            q=R*R-(x-t)**2
            if q>=0:
                h=isqrt(q); C.update([(t,y+h),(t,y-h)])
        for t in Y:
            q=R*R-(y-t)**2
            if q>=0:
                h=isqrt(q); C.update([(x+h,t),(x-h,t)])
    C.update((x,y) for x in X for y in Y)
    for (x,y),(u,v) in combinations(P,2):
        dx,dy=u-x,v-y; L=dx*dx+dy*dy; T=4*R*R-L
        if T<0:continue
        k=isqrt((T*K*K)//L)
        for sign in (-1,1):
            C.add((((x+u)*K-sign*dy*k)//(2*K),((y+v)*K+sign*dx*k)//(2*K)))
    C=np.array(sorted((x,y) for x,y in C if -2<=x<=D+2 and -2<=y<=D+2),dtype=np.int64)
    global _C, _PTS
    _C=C; _PTS=np.array(P,dtype=np.int64)
    # Fixed chunk size preserves deterministic representative selection.
    jobs=[(a,min(a+4096,len(C))) for a in range(0,len(C),4096)]
    M=[{} for _ in range(10)]
    nworkers=min(workers(),max(1,len(jobs)))
    if nworkers==1:
        for parts in map(_mask_chunk,jobs):
            for i,part in enumerate(parts): M[i].update(part)
        M=list(map(_prune,M))
    else:
        # Linux fork shares the read-only candidate and point arrays. Each worker
        # allocates only a bounded distance block, not the full distance matrix.
        with get_context('fork').Pool(nworkers) as pool:
            for parts in pool.imap(_mask_chunk,jobs,chunksize=1):
                for i,part in enumerate(parts): M[i].update(part)
            M=pool.map(_prune,M,chunksize=1)
    return M,len(C)


def _mask_chunk(job):
    a,b=job; C=_C[a:b]; pts=_PTS; n=len(pts)
    M=[{} for _ in range(10)]
    for i in range(10):
        arr=C[np.sum((C-np.array(A[i],dtype=np.int64))**2,axis=1)<=RR] if i<9 else C[np.all((C>=R-2)&(C<=D//2+2),axis=1)]
        flags=np.zeros(len(arr),dtype=np.int64)
        for k,h in enumerate(B):
            lo,hi,bot,top=h[i]; bad=np.zeros(len(arr),dtype=bool)
            if lo is not None:bad|=arr[:,0]<=lo+2
            if hi is not None:bad|=arr[:,0]>=hi-2
            if bot is not None:bad|=arr[:,1]<=bot+2
            if top is not None:bad|=arr[:,1]>=top-2
            flags|=bad.astype(np.int64)<<k
        # Cap temporary distance arrays as witness size increases.
        block=max(1,min(1024,1000000//n))
        for a in range(0,len(arr),block):
            z=arr[a:a+block]; d=(z[:,None,0]-pts[None,:,0])**2+(z[:,None,1]-pts[None,:,1])**2
            packed=np.packbits(d<=RR,axis=1,bitorder='little')
            for raw,flag,xy in zip(packed,flags[a:a+block],z):
                m=int.from_bytes(raw.tobytes(),'little')|(int(flag)<<n)
                M[i][m]=tuple(map(int,xy))
    return M


def _prune(group):
    keys=[]
    for m in sorted(group,key=lambda v:(-v.bit_count(),v)):
        if not any(m&k==m for k in keys):keys.append(m)
    return {m:group[m] for m in keys}

def search(M,n,maxnodes=0):
    FULL=(1<<n)-1; masks=[tuple(m) for m in M]; SUP=[]
    for ms in masks:
        support=[0]*n
        for k,m in enumerate(ms):
            b=m
            while b:
                low=b&-b;support[low.bit_length()-1]|=1<<k;b-=low
        SUP.append(support)
    @lru_cache(maxsize=100000)
    def bounds(i,domain):
        u=0;l=FULL;b=domain
        while b:
            low=b&-b;b-=low;m=masks[i][low.bit_length()-1];u|=m;l&=m
        return u,l
    nodes=0
    @lru_cache(maxsize=100000)
    def solve(domains):
        nonlocal nodes
        nodes+=1
        if maxnodes and nodes>maxnodes:raise TimeoutError('node limit')
        if nodes%100000==0:print('nodes',nodes,flush=True)
        domains=list(domains)
        while True:
            if not all(domains):return None
            ub=[];covered=0
            for i,d in enumerate(domains):
                u,l=bounds(i,d);ub.append(u);covered|=l
            todo=FULL&~covered
            if not todo:return tuple(masks[i][(d&-d).bit_length()-1] for i,d in enumerate(domains))
            seen=0;multiple=0
            for u in ub:multiple|=seen&u;seen|=u
            if todo&~seen:return None
            mandatory=todo&~multiple
            if not mandatory:break
            for i,u in enumerate(ub):
                b=mandatory&u
                while b:
                    low=b&-b;b-=low;domains[i]&=SUP[i][low.bit_length()-1]
        best=None;score=None;b=todo
        while b:
            low=b&-b;b-=low;j=low.bit_length()-1
            choices=[(i,d&SUP[i][j]) for i,d in enumerate(domains) if d&SUP[i][j]]
            sc=(len(choices),sum((1000000*d.bit_count())//domains[i].bit_count() for i,d in choices))
            if score is None or sc<score:score=sc;best=choices
        for i,d in best:
            nxt=list(domains);nxt[i]=d;ans=solve(tuple(nxt))
            if ans is not None:return ans
        return None
    result=solve(tuple((1<<len(m))-1 for m in masks))
    return (None if result is None else [M[i][m] for i,m in enumerate(result)]),nodes

def read(p):
    P=sorted(set(tuple(map(int,l.split())) for l in Path(p).read_text().splitlines() if l.strip()))
    assert all(a in P for a in A) and all(0<=x<=D and 0<=y<=D for x,y in P)
    return P

def write(p,P):
    p=Path(p);tmp=p.with_suffix('.tmp');tmp.write_text(''.join(f'{x} {y}\n' for x,y in sorted(P)));tmp.replace(p)

def uncover(C,P,batch):
    C=np.array(C,dtype=float)/D; V=[(0,0),(0,1),(1,0),(1,1)]
    for a,b in combinations(C,2):
        v=2*(b-a);t=b@b-a@a
        for k in (0,1):
            if abs(v[1-k])>1e-12:
                for z in (0,1):
                    w=(t-v[k]*z)/v[1-k]
                    if 0<=w<=1:V.append((z,w) if k==0 else (w,z))
    for a,b,c in combinations(C,3):
        v=2*np.array([b-a,c-a]);t=np.array([b@b-a@a,c@c-a@a])
        if abs(np.linalg.det(v))>1e-12:
            z=np.linalg.solve(v,t)
            if np.all((z>=0)&(z<=1)):V.append(tuple(z))
    V=np.array(V);dist=np.min(np.sum((V[:,None,:]-C[None,:,:])**2,axis=2),axis=1)
    new=[];old=set(P)
    for k in np.argsort(-dist):
        if dist[k]<=RR/D**2:break
        q=tuple(map(int,np.rint(V[k]*D)))
        if q not in old:new.append(q);old.add(q)
        if len(new)>=batch:break
    return new,float(np.sqrt(max(dist)))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--witness',default='seed.txt');ap.add_argument('--output',default='witness.txt');ap.add_argument('--iterations',type=int,default=100);ap.add_argument('--batch',type=int,default=8);ap.add_argument('--verify',action='store_true');ap.add_argument('--maxnodes',type=int,default=0);ap.add_argument('--soft-seconds',type=int,default=0);a=ap.parse_args()
    P=read(a.witness)
    started=time.monotonic()
    print("CPU workers:",workers(),flush=True)
    for it in range(1 if a.verify else a.iterations):
        if a.soft_seconds and time.monotonic()-started>=a.soft_seconds:
            print('NOT CERTIFIED: soft time budget; witness saved',flush=True);raise SystemExit(2)
        t=time.monotonic();M,nc=enumerate_masks(P);print('iteration',it,'points',len(P),'centers',nc,'groups',[len(m) for m in M],'enum seconds',round(time.monotonic()-t,2),flush=True)
        C,nodes=search(M,len(P)+len(B),a.maxnodes);print('nodes',nodes,'elapsed',round(time.monotonic()-t,2),'feasible',C is not None,flush=True)
        if C is None:
            write(a.output,P);print('PASS: complement excluded',flush=True);return
        if a.verify:print('NOT CERTIFIED: relaxation feasible',flush=True);raise SystemExit(2)
        new,r=uncover(C,P,a.batch);print('radius',r,'new',len(new),'configuration',C,flush=True)
        if not new:print('Discovery stalled; inspect configuration',flush=True);raise SystemExit(2)
        P=sorted(set(P)|set(new));write(a.output,P)
    print('NOT CERTIFIED: iteration limit; witness saved',flush=True);raise SystemExit(2)
if __name__=='__main__':main()
