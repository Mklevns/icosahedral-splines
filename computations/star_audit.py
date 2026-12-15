"""Independent audit of four C^1 closed tetrahedral stars, Python 3.10+, stdlib.
Run with python star_audit.py. Assertions are the checks; running with -O is refused. No certificate is read.
Coordinates are exact in Q(phi), phi^2=phi+1. All degree cutoffs are inclusive.

Every interior face is the cone on a link edge ij. Its jump is L_ij^2 q_ij.
On the dual graph the jump is a gradient iff it sums to zero around each
link vertex. Indeed the link is a triangulated 2-sphere, whose dual 2-cell
boundaries span the graph cycle space. Pick a consistent sphere orientation.
The two endpoints of a link edge get opposite incidence signs, so the
cofactor matrix uses ordinary signed incidence with polynomial entries.
Its kernel parametrizes splines modulo a single global polynomial. Split by
homogeneous degree about the center. Use sparse Gaussian elimination over
the characteristic-zero field. A displaced center gives a single comparison
instance only. Its dimensions are not asserted to be generic minima.

The second calculation uses fixed tetrahedra and signed fixed internal faces.
It gives upper limits on what one full-core multiplicity count can prove,
not dimensions of true isotypic kernels. The character tables are verified
for orthogonality and dimension. 'net' subtracts the global polynomial
multiplicity before taking positive parts. 'graded' takes the positive parts
separately in each homogeneous degree before summing. All totals are in
dimensions, with multiplicity weighted by character degree.
"""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import comb

# Pair a+b*phi, in the positive real embedding.
class K:
    __slots__ = ('a','b')
    def __init__(self,a=0,b=0):
        self.a, self.b = a,b
    def __repr__(self):
        return str(self.a) if not self.b else f'({self.a}+{self.b}phi)'
    def __hash__(self):
        return hash((self.a,self.b)) if self.b else hash(self.a)
    def __eq__(self,x):
        if isinstance(x,K):
            return self.a==x.a and self.b==x.b
        return not self.b and self.a==x
    def __bool__(self):
        return bool(self.a or self.b)
    def __neg__(self):
        return K(-self.a,-self.b)
    def __add__(self,x):
        if isinstance(x,K):
            return K(self.a+x.a,self.b+x.b)
        return K(self.a+x,self.b)
    __radd__=__add__
    def __sub__(self,x):
        return self+(-x)
    def __rsub__(self,x):
        return -self+x
    def __mul__(self,x):
        if isinstance(x,K):
            t=self.b*x.b
            return K(self.a*x.a+t,self.a*x.b+self.b*x.a+t)
        return K(self.a*x,self.b*x)
    __rmul__=__mul__
    def conj(self):
        return K(self.a+self.b,-self.b)
    def inv(self):
        c=self.conj()
        return c*Q(1,(c*self).a)
    def integer(self):
        assert not self.b and int(self.a)==self.a
        return int(self.a)

phi=K(0,1)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def cross(x,y):
    return tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3))
def det(x,y,z):
    return dot(x,cross(y,z))
def change_sign(v,s):
    return tuple(s*a for a in v)

def star(kind):
    if kind in ('Alfeld','WF'):
        points=[v for v in product([-1,1],repeat=3) if v[0]*v[1]*v[2]==1]
        triangles=list(combinations(range(4),3))
        if kind=='WF':
            # use -v/3 at the centroid of the face opposite v
            points+=[change_sign(v,Q(-1,3)) for v in points]
            triangles=[(*edge,4+i) for i in range(4)
                       for edge in combinations([j for j in range(4) if j!=i],2)]
    else:
        if kind=='O':
            points=[tuple(s*int(i==j) for i in range(3)) for j in range(3) for s in (-1,1)]
            target=0
        else:
            assert kind=='I'
            points=[]
            for a,b in product([-1,1],repeat=2):
                v=(0,a,b*phi)
                points.extend(v[i:]+v[:i] for i in range(3))
            target=phi
        triangles=[t for t in combinations(range(len(points)),3)
                   if all(dot(points[i],points[j])==target for i,j in combinations(t,2))]
    points=[tuple(x if isinstance(x,K) else K(x) for x in v) for v in points]
    edges={}
    for i,t in enumerate(triangles):
        assert det(*(points[j] for j in t))
        for e in combinations(t,2):
            edges.setdefault(e,[]).append(i)
    assert all(len(pair)==2 for pair in edges.values())
    assert len(points)-len(edges)+len(triangles)==2
    return points,triangles,edges

def monomials(m):
    return [(i,j,m-i-j) for i in range(m+1) for j in range(m-i+1)]

def cofactor_nullity(points,edges,m):
    basis={}
    cols=0
    for i,j in edges:
        normal=cross(points[i],points[j])
        for a in monomials(m-2):
            cols+=1
            col={}
            for k,x in enumerate(normal):
                for l,y in enumerate(normal):
                    if x and y:
                        b=tuple(a[u]+(k==u)+(l==u) for u in range(3))
                        for v,s in [(i,1),(j,-1)]:
                            col[v,b]=col.get((v,b),0)+x*y*s
            while col:
                r=min(col)
                lead=col[r]
                if r not in basis:
                    inv=lead.inv()
                    basis[r]={u:v*inv for u,v in col.items()}
                    assert basis[r][r]==1
                    break
                for u,v in basis[r].items():
                    t=col.get(u,0)-lead*v
                    if t:
                        col[u]=t
                    else:
                        col.pop(u,None)
    return cols-len(basis)

def orthogonal_group(P):
    # Map an ordered basis to each triple with identical Gram matrix.
    b=next(t for t in combinations(P,3) if det(*t))
    def gram(u):
        return tuple(dot(x,y) for x in u for y in u)
    g=gram(b)
    for B in permutations(P,3):
        if gram(B)!=g:
            continue
        pre={tuple(dot(y,x) for x in B):i for i,y in enumerate(P)}
        perm=tuple(pre.get(tuple(dot(y,x) for x in b)) for y in P)
        if None in perm:
            continue
        assert len(set(perm))==len(P)
        denom=det(*b).inv()
        tr=sum(det(*(b[:i]+(B[i],)+b[i+1:])) for i in range(3))*denom
        sign=(det(*B)*denom).integer()
        assert sign in (-1,1)
        yield perm,tr,sign,b,B

def chars(kind,P,perm,tr,sign,b,B):
    if kind=='I':
        t=tr*sign  # rotation character, untwisted by central inversion
        row={'1':1,'3':t,'3p':t.conj(),'4':{K(3):4,K(-1):0,K(0):1,phi:-1,1-phi:-1}[t],
             '5':t*t-t-1}
    else:
        if kind=='O':
            # Signed permutations act on four unoriented body diagonals.
            D=[(1,i,j) for i,j in product([-1,1],repeat=2)]
            idx={change_sign(x,s):i for i,x in enumerate(D) for s in (-1,1)}
            def image(x):
                return tuple(sum(dot(x,v)*w[i] for v,w in zip(b,B)) for i in range(3))
            p=[idx[image(x)] for x in D]
        else:
            p=perm[:4]
        assert sorted(p)==list(range(4))
        sg=(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
        std=sum(i==x for i,x in enumerate(p))-1
        two=sum({p[0],p[j]} in ({0,j},set(range(4))-{0,j}) for j in range(1,4))-1
        row={'1':1,'sgn':sg,'2':two,'std':std,'std*sgn':std*sg}
    if kind in ('O','I'):
        row={name+suffix:val*w for name,val in row.items() for suffix,w in [('+',1),('-',sign)]}
    return {name:v if isinstance(v,K) else K(v) for name,v in row.items()}

def count(kind,P,T,E):
    group=[]
    ix={t:i for i,t in enumerate(T)}
    for p,tr,s,b,B in orthogonal_group(P):
        act=lambda t:tuple(sorted(p[j] for j in t))
        pt=[ix[act(t)] for t in T]
        fixed=sum(j==k for j,k in enumerate(pt))
        oriented=sum(1 if pt[i]==i else -1 for e,(i,j) in E.items() if act(e)==e)
        # det(1-tg) = 1-tr*t + det(g)*tr*t^2 - det(g)*t^3.
        h=[K(1)]
        for m in range(1,6):
            h.append(tr*h[-1]-(s*tr*h[-2] if m>=2 else 0)+(s*h[-3] if m>=3 else 0))
        raw=[fixed*x-oriented*(x-(h[m-2] if m>=2 else 0)) for m,x in enumerate(h)]
        group.append((chars(kind,P,p,tr,s,b,B),h,raw))
    n=len(group)
    assert n=={'Alfeld':24,'WF':24,'O':48,'I':120}[kind]
    dim={k:v.integer() for k,v in next(c for c,h,r in group if h[1]==3 and h[2]==6).items()}
    assert sum(v*v for v in dim.values())==n
    for i,j in product(dim,repeat=2):
        assert sum(c[i]*c[j] for c,h,r in group)==n*int(i==j)
    def mult(k,m,subtract):
        z=sum(c[k]*(r[m]-subtract*h[m]) for c,h,r in group)
        return (z*Q(1,n)).integer()
    raw={k:[mult(k,m,0) for m in range(6)] for k in dim}
    net={k:[mult(k,m,1) for m in range(6)] for k in dim}
    for d in (3,4,5):
        pol=comb(d+3,3)
        assert sum(dim[k]*sum(raw[k][:d+1]) for k in dim)==len(T)*pol-len(E)*(d+1)**2
        def score(blocks,graded=False):
            return {k:dim[k]*(sum(max(x,0) for x in v[:d+1]) if graded else max(sum(v[:d+1]),0))
                    for k,v in blocks.items()}
        a,b,c=score(raw),score(net),score(net,True)
        print(' d',d,'max raw',max(a.values()),'sum raw',sum(a.values()),'net',sum(b.values()),
              'graded net',sum(c.values()),'raw contributions',{k:x for k,x in a.items() if x})

if __name__=='__main__':
    for kind in ('Alfeld','WF','O','I'):
        P,T,E=star(kind)
        print(kind,'tetrahedra',len(T),'interior faces',len(E))
        for scale in [0,1]:
            center=[Q(x*scale,100) for x in (1,3,7)]
            V=[tuple(x-y for x,y in zip(v,center)) for v in P]
            jumps=[cofactor_nullity(V,E,m) for m in range(2,6)]
            print(' center',scale,'* (1,3,7)/100. Extra by degree 2..5',jumps,
                  'total d=3,4,5',[comb(d+3,3)+sum(jumps[:d-1]) for d in (3,4,5)])
        count(kind,P,T,E)
