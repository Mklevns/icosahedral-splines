"""Exact check for the cubic proof, Python 3.10+, standard library only.
No random choices, numerical tolerances, symbolic centre or mesh inputs.
Run python check.py to check the supplied JSON, or --write to create it.
"""
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction
import json, hashlib, sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
Z=(0,0)
U=(1,0)
F=(0,1)

def add(x,y):
    return (x[0]+y[0],x[1]+y[1])
def neg(x):
    return (-x[0],-x[1])
def mul(x,y):
    a,b=x
    c,d=y
    return (a*c+b*d,a*d+b*c+b*d)
def divide(x,y):
    c,d=y
    n=c*c+c*d-d*d
    a,b=mul(x,(c+d,-d))
    assert n and a%n==b%n==0
    return (a//n,b//n)
def dot(x,y):
    s=Z
    for a,b in zip(x,y):
        s=add(s,mul(a,b))
    return s

def det(M):
    """Bareiss elimination over Z[phi], with exact divisions."""
    A=[row[:] for row in M]
    n=len(A)
    sign=1
    last=U
    for j in range(n-1):
        k=next((k for k in range(j,n) if A[k][j]!=Z),None)
        if k is None:return Z
        if k!=j:
            A[k],A[j]=A[j],A[k]
            sign=-sign
        pivot=A[j][j]
        for i in range(j+1,n):
            for h in range(j+1,n):
                A[i][h]=divide(add(mul(pivot,A[i][h]),neg(mul(A[i][j],A[j][h]))),last)
        last=pivot
    return mul((sign,0),A[-1][-1])

def residue(x):
    return (x[0]+4*x[1])%11

def moddet(A):
    M=[[residue(x) for x in row] for row in A]
    d=1
    for j in range(len(M)):
        k=next(i for i in range(j,len(M)) if M[i][j]%11)
        if k!=j:
            d=-d
            M[j],M[k]=M[k],M[j]
        d=d*M[j][j]%11
        for i in range(j+1,len(M)):
            t=M[i][j]*pow(M[j][j],-1,11)%11
            M[i]=[(a-t*b)%11 for a,b in zip(M[i],M[j])]
    return d

P=[]
for a,b in product((-1,1),repeat=2):
    v=(Z,(a,0),(0,b))
    P.extend(v[k:]+v[:k] for k in range(3))
E=[(i,j) for i,j in combinations(range(12),2) if dot(P[i],P[j])==F]
T=[t for t in combinations(range(12),3) if all(e in E for e in combinations(t,2))]
assert len(E)==30 and len(T)==20 and T[0]==(0,1,2)
for i in range(12):
    adj=[j for j in range(12) if dot(P[i],P[j])==F]
    assert len(adj)==5
    # Local conjugate identity from the degree-two proof.
    for a,b in product(range(3),repeat=2):
        def bar(x):
            return (x[0]+x[1],-x[1])
        assert dot([P[j][a] for j in adj],[bar(P[j][b]) for j in adj])==neg(mul(P[i][a],bar(P[i][b])))
def fixed(t):
    edges=[(i,j) for i,j in E if i not in t or j not in t]
    rows=[(i,a) for i in range(12) if i not in t for a in range(3)]
    M=[[P[v][a] if u==i else P[u][a] if v==i else Z for u,v in edges] for i,a in rows]
    assert len(M)==len(edges)==27
    return M,rows,edges
M,rows,edges=fixed(T[0])
d=det(M)
print('determinant for (0,1,2), coefficient pair in (1,phi):',d)
assert residue(d)==moddet(M)==6
for t in T:
    B,_,_=fixed(t)
    assert det(B) in (d,neg(d))
    assert moddet(B) in (5,6)
print('All 20 complementary matrices are nonsingular. Conjugate identities hold.')

def encode(x):
    h=Fraction(x[1],2)
    return [str(x[0]+h),str(h)]
rr=[f'v{i}_{a}' for i,a in rows]
cc=[f'e{i}_{j}' for i,j in edges]
ambient=dict(H=0,edges=[dict(id=e,height=0) for e in cc],
             vertices=[dict(id=v,dim=1,height=0) for v in rr],
             entries=[dict(v=rr[i],e=cc[j],val=[encode(x)]) for i,row in enumerate(M)
                      for j,x in enumerate(row) if x!=Z])
digest=hashlib.sha256(json.dumps(ambient,sort_keys=True,separators=(',',':')).encode()).hexdigest()
cert=dict(kind='nonexistence',field=dict(kind='quadratic',D=5),schema_version='0.1',
          tier=1,linearity_mode='K_linear',ambient=ambient,ambient_sha256=digest,
          minor=dict(columns=cc,rows=[[r,0] for r in rr]),reduction=dict(p=11,root=7))
path=Path(__file__).with_name('fixed27.json')
data=(json.dumps(cert,sort_keys=True,indent=2)+'\n').encode()
if sys.argv[1:]==['--write']:
    path.write_bytes(data)
elif sys.argv[1:]:
    raise SystemExit("usage: python check.py [--write]")
assert data==path.read_bytes()
print('fixed27.json reproduced. Run the ECC verifier separately.')
