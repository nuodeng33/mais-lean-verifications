# MAIS #22: arithmetic cross-check at p=5

Original mathematical work: **Iris Garvy** ([@iris-garvy](https://github.com/iris-garvy)); see [the original issue](https://github.com/Math-for-AI-Safety/MAIS/issues/22) and [her attached manuscript](https://github.com/user-attachments/files/31285369/llc-fourier.pdf). This note independently checks the sign discrepancy between the issue summary and the attached manuscript. It is not a Lean formalization or an assessment of the full manuscript.

At p=5 and H=9, the real Fourier construction in equations (5) and (8) gives the modular-addition table by cyclic character orthogonality. Its Jacobian has rank at least 105: two exact reductions of the cyclotomic entries produce nonzero 105-by-105 minors, with determinants 30 modulo 41 and 47 modulo 61. The reductions both use a primitive twentieth root and denominators prime to the residue characteristic; hence a nonzero reduced minor certifies a nonzero characteristic-zero minor.

By using the selected 105 outputs as local coordinates and retaining the 30 unselected inputs, the inverse function theorem bounds the sublevel volume by C times δ^(105/2) in a sufficiently small fixed neighborhood. This rules out 95/2 from the issue summary at p=5 and is consistent with the manuscript's 105/2. It does not give the exact real rank, the full exponent formula, or its multiplicity.

Run each Python listing separately with Python 3 (standard library only).

## p5_jacobian_mod41.py

```python
"""Exact modular specialization of PDF equations (5),(8) at p=5."""
import hashlib
p, q, P = 5, 2, 41
z, i = 10, 9
assert pow(z,5,P)==1 and z!=1 and i*i%P==P-1
def inv(n): return pow(n,-1,P)
def cs(k,a):
    w=pow(z,k*a,P)
    return (w+inv(w))*inv(2)%P, (w-inv(w))*inv(2*i)%P
x=[[inv(2)]*p]; y=[[inv(2)]*p]
V=[[(1-2*sum(sum(cs(k,c)) for k in range(1,q+1)))*inv(p)%P for c in range(p)]]
for k in range(1,q+1):
    C,S=map(list,zip(*(cs(k,a) for a in range(p))))
    x += [C,S,S,C]; y += [C,[-s%P for s in S],C,S]
    vC=[c*inv(p)%P for c in C]; vS=[s*inv(p)%P for s in S]
    V += [vC,vC,vS,vS]
H=len(x)
A=[]
for a in range(p):
  for b in range(p):
    for c in range(p):
      row=[0]*(3*p*H)
      pred=0
      for j in range(H):
        s=(x[j][a]+y[j][b])%P
        pred+=V[j][c]*s*s
        row[3*p*j+a]=row[3*p*j+p+b]=2*V[j][c]*s%P
        row[3*p*j+2*p+c]=s*s%P
      assert pred%P==int((a+b)%p==c)
      A.append(row)
print("Jacobian byte SHA-256:", hashlib.sha256(bytes(sum(A,[]))).hexdigest())
original=[row[:] for row in A]
perm=list(range(len(A)))
cols=[]
det=1
rank=0
for c in range(len(A[0])):
    r=next((r for r in range(rank,len(A)) if A[r][c]),None)
    if r is None: continue
    A[r],A[rank]=A[rank],A[r]
    perm[r],perm[rank]=perm[rank],perm[r]
    cols.append(c)
    det=det*A[rank][c]%P
    pivot=inv(A[rank][c])
    for r in range(rank+1,len(A)):
        f=A[r][c]*pivot%P
        if f: A[r]=[(a-f*b)%P for a,b in zip(A[r],A[rank])]
    rank+=1
assert rank==105
print(f"rank_F{P}(J) = {rank}, hence real rank(J) >= {rank}")

rows=perm[:rank]
assert len(set(rows))==len(set(cols))==rank
print("Ordered rows (0-based):", rows)
print("Ordered columns (0-based):", cols)
# Independent determinant elimination on the isolated original minor.
B=[[original[r][c] for c in cols] for r in rows]
D=1
for c in reversed(range(rank)):
    r=next(r for r in range(c,-1,-1) if B[r][c])
    if r!=c:
        D=-D
        B[r],B[c]=B[c],B[r]
    d=B[c][c]
    D=D*d%P
    for r in range(c):
        scale=B[r][c]*inv(d)%P
        if scale:
            for t in range(c+1): B[r][t]=(B[r][t]-scale*B[c][t])%P
assert D==det and D!=0
print("Isolated minor determinant (mod 41):",D)
```

## recheck_mod61.py

```python
"""Independent Eq (5),(8) certificate; use F61, different from the author checker."""
from itertools import product
from hashlib import sha256
q = 61
iv = lambda x: pow(x, q-2, q)
z = next(x for x in range(2,q) if pow(x,5,q)==1)
i = next(x for x in range(2,q) if (x*x+1)%q == 0)
eta = z*i%q
assert pow(eta,20,q)==1 and pow(eta,10,q)!=1 and pow(eta,4,q)!=1
assert (pow(eta,8,q)-pow(eta,6,q)+pow(eta,4,q)-pow(eta,2,q)+1)%q==0
def cos(k,a): return (pow(z,k*a%5,q)+pow(z,-k*a%5,q))*iv(2)%q
def sin(k,a): return (pow(z,k*a%5,q)-pow(z,-k*a%5,q))*iv(2*i)%q
def value(j,a,b,c):
    if j==0:
        return iv(2),iv(2),(1-2*sum(cos(k,c)+sin(k,c) for k in (1,2)))*iv(5)%q
    k,s = divmod(j-1,4); k+=1
    ca,sa,cb,sb=cos(k,a),sin(k,a),cos(k,b),sin(k,b)
    x,y = ((ca,cb),(sa,-sb),(sa,cb),(ca,sb))[s]
    return x,y,(cos(k,c) if s<2 else sin(k,c))*iv(5)%q
rows=list(product(range(5),repeat=3))
cols=list(product(range(9),range(3),range(5)))
J=[]
for a,b,c in rows:
    W=[value(j,a,b,c) for j in range(9)]
    assert sum(v*(x+y)**2 for x,y,v in W)%q==int((a+b)%5==c)
    out=[]
    for j,block,t in cols:
        x,y,v=W[j]; s=x+y
        out.append(((2*v*s if block<2 else s*s) if (a,b,c)[block]==t else 0)%q)
    J.append(out)
# Use descending candidate columns, deepest admissible row, and eliminate below.
A=[row[:] for row in J]; rowids=list(range(len(rows))); colids=[]
for col in reversed(range(len(cols))):
    k=len(colids)
    matches=[r for r in range(k,len(rows)) if A[r][col]]
    if not matches: continue
    r=matches[-1]
    A[r],A[k]=A[k],A[r]; rowids[r],rowids[k]=rowids[k],rowids[r]
    colids.append(col)
    for r in range(k+1,len(rows)):
        if A[r][col]:
            mult=A[r][col]*iv(A[k][col])%q
            A[r]=[(x-mult*y)%q for x,y in zip(A[r],A[k])]
selected_rows=rowids[:len(colids)]
minor=[[J[r][c] for c in colids] for r in selected_rows]
def det(rows):
    mat=[r[:] for r in rows]; d=1
    for k in range(len(mat)):
        p=next((r for r in range(k,len(mat)) if mat[r][k]),None)
        if p is None: return 0
        if p!=k: mat[p],mat[k]=mat[k],mat[p]; d=-d
        u=mat[k][k]; d=d*u%q
        for r in range(k+1,len(mat)):
            m=mat[r][k]*iv(u)%q
            if m: mat[r][k:]=[(x-m*y)%q for x,y in zip(mat[r][k:],mat[k][k:])]
    return d
digest = lambda a: sha256(bytes(x for r in a for x in r)).hexdigest()
print(f'q={q} z={z} i={i} eta={eta}; 125 residue outputs match target')
print(f'J 125x135 sha256={digest(J)}')
print(f'minor {len(minor)}x{len(minor)} sha256={digest(minor)} det={det(minor)}')
print('rows0',selected_rows)
print('cols0',colids)
assert len(minor) >= 105 and det(minor)
```
