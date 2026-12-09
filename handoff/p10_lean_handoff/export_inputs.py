#!/usr/bin/env python3
"""Data convenience only; no certificate search, no mathematical trust claim."""
import hashlib
import json
from pathlib import Path
from fractions import Fraction

ROOT = Path(__file__).resolve().parent
REF = ROOT / 'reference' / 'p10_nonattainment_verified'
D, R, K = 10**6, 218240, 10**9
A = [(i*D//2,j*D//2) for i in range(3) for j in range(3)]
PROFILES = [(29999,29999,44999),(19999,29999,57999),(14999,19999,74999),
            (19999,44999,39999),(39999,19999,42999),(44999,14999,44999),
            (9999,34999,64999),(24999,29999,51999),(34999,34999,29999)]

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

B=[]
for o,t,m in PROFILES:
    x,y,z=Fraction(o+1,D),Fraction(t,D),Fraction(m+1,D)
    d=Fraction(1,3)-2*x; q=Fraction(1,3)-x-z-Fraction(11,50)
    require(d>0 and q>0 and q*q*d*d>4*y*y*(Fraction(11,50)**2-d*d/4),'profile inequality')
    H=[]
    for i in range(3):
        for j in range(3):
            if j==1:
                u=(0,666667,D)[i]; H.append((u-m,u+m,0,D))
            else:
                u=(166667,500000,833333)[i]; v=140883 if j==0 else 859117
                H.append((u-o,u+o,v-t,v+t))
    H.append((333333-m,333333+m,0,D))
    V=[(H[3*j+i][2],H[3*j+i][3],H[3*j+i][0],H[3*j+i][1]) for i in range(3) for j in range(3)]
    V.append((H[9][2],H[9][3],H[9][0],H[9][1]))
    B.extend([H,V])

instances=[]
for name,path,n,box,groups,nc,nodes in [
    ('corner','previous_boundary_certificates/p10_classIII/witness.txt',209,(0,R,0,R),[8,96,10,90,347,120,9,111,9,32],18900,29),
    ('side','previous_boundary_certificates/p10_classII/witness.txt',349,(0,R,R,D//2),[15,249,14,266,953,324,18,377,17,235],52427,67),
    ('complement','results/witness.txt',1333,(R,D//2,R,D//2),[543,5975,552,4930,11388,4464,495,3769,431,4281],937362,805)]:
    raw=(REF/path).read_bytes(); p=[tuple(map(int,l.split())) for l in raw.decode().splitlines() if l.strip()]
    require(len(p)==len(set(p))==n, f'{name}: count or duplicates')
    require(all(a in p for a in A) and all(0<=x<=D and 0<=y<=D for x,y in p), f'{name}: invalid point')
    if name=='complement': p=sorted(p)
    instances.append(dict(name=name,source_path=path,source_sha256=hashlib.sha256(raw).hexdigest(),points=p,extra_box=box,neighborhoods=B if name=='complement' else [],expected_candidates=nc,expected_group_sizes=groups,expected_search_nodes=nodes))
require(4*R<D and (18*R+3*D)**2>48*D*D and 50*R<11*D,'radius check')
obj=dict(scale=D,radius=R,radical_scale=K,expanded_radius=R+3,expanded_coordinate_tolerance=2,anchors=A,profile_widths=PROFILES,box_order=['xmin','xmax','ymin','ymax'],layout_order='H1,V1,H2,V2,...,H9,V9',instances=instances)
(ROOT/'inputs.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
print('Exported exact inputs:',[(i['name'],len(i['points']),i['source_sha256']) for i in instances])
