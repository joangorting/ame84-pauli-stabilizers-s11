# Case (b), exact: the ten tuples OR of bbvp.c are one representative in each orbit; chart group facts with integer vectors (an element of 2O is v/|v|, v in {-1,0,1}^4, |v|^2 in {1,2,4})
import itertools, math
def qm(a,b): return (a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]-(a[2]*b[3]-a[3]*b[2]), a[0]*b[2]+a[2]*b[0]-(a[3]*b[1]-a[1]*b[3]), a[0]*b[3]+a[3]*b[0]-(a[1]*b[2]-a[2]*b[1]))
G=[]
for v in range(81):   # same enumeration as setup() in bbvp.c
    q=[];t=v
    for k in range(4): q.append(t%3-1); t//=3
    n=sum(x!=0 for x in q)
    if n in (1,2,4) and next(x for x in q if x)>0: G.append(tuple(q))
assert len(G)==24; k=next(i for i,g in enumerate(G) if g==(1,0,0,0)); G[0],G[k]=G[k],G[0]; N2=lambda q:sum(x*x for x in q)
def idx(q):   # element of G proportional to the integer vector q, exactly
    r=[i for i,g in enumerate(G) if sum(a*b for a,b in zip(q,g))**2==N2(q)*N2(g)]; assert len(r)==1; return r[0]
mul=[[idx(qm(a,b)) for b in G] for a in G]; E=[idx(e) for e in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))]
cos=[None]*24; rep=[]
for i in range(24):
    if cos[i] is None:
        for e in E: cos[mul[e][i]]=len(rep)
        rep.append(i)
assert len(rep)==6 and all(cos[mul[i][e]]==cos[i] for i in range(24) for e in E); print("closed under products; 24 elements up to sign, Pauli subgroup normal, 6 cosets")
M=[[cos[mul[a][b]] for b in rep] for a in rep]; assert all(M[cos[i]][cos[j]]==cos[mul[i][j]] for i in range(24) for j in range(24)); TR=[cos[idx((G[a][0],G[a][1],-G[a][2],G[a][3]))] for a in rep]
nonab=any(M[a][b]!=M[b][a] for a in range(6) for b in range(6)); print("quotient of order 6, non-abelian:",nonab,"| transposition well defined on cosets:",all(cos[idx((g[0],g[1],-g[2],g[3]))]==TR[cos[i]] for i,g in enumerate(G)))
OR=[(0,0,0,0),(0,0,0,1),(0,0,0,2),(0,0,1,1),(0,0,1,2),(0,0,1,5),(0,0,2,2),(0,0,2,3),(0,1,2,3),(0,1,2,5)]
T=set(itertools.product(range(6),repeat=4)); hit=[]
while T:
    r=T.pop(); orb={r}; st=[r]
    while st:
        t=st.pop()
        for c in [tuple(M[a][x] for x in t) for a in range(6)]+[tuple(M[x][a] for x in t) for a in range(6)]+[tuple(t[i] for i in p) for p in itertools.permutations(range(4))]+[tuple(TR[x] for x in t)]:
            if c not in orb: orb.add(c); st.append(c)
    T-=orb; hit.append(([o for o in OR if o in orb],len(orb)))
print("orbits",len(hit),"sizes",sorted(n for _,n in hit),"each contains exactly one tuple of OR:",all(len(h)==1 for h,_ in hit)); assert len(hit)==10 and all(len(h)==1 for h,_ in hit)
# step 3: for every coset representative g, exactly 4 of the 16 pairs (i,j) fix g up to sign, and they act on x by pairs of sign flips (conjugation by a Pauli)
for g in range(24):
    P=[(i,j) for i in range(4) for j in range(4) if mul[mul[E[i]][g]][E[j]]==g]; assert len(P)==4 and {j for _,j in P}=={0,1,2,3}
print("for all 24 g: 4 of 16 pairs (i, j) give E_i g E_j = +-g, one for every j")
# t^2 bound: (1+t)/sqrt2 = 1 at t = sqrt2-1 and 1-3t^2 > 0: 3(3-2 sqrt2) < 1 <=> 8 < 6 sqrt2 <=> 64 < 72
assert 64<72; print("1 - 3 t^2 > 0 checked as 64 < 72")
