# Finite facts used in the Statement V text, recomputed from scratch with integers only (plus exact Q(sqrt2)-free arguments).
import itertools, collections, math
pc=lambda x: bin(x).count('1')
# 1. subspaces of F_2^8 of dimension 4 by rank of the symplectic form, total number 200787
def sp(a,b): return (pc((a&15)&(b>>4))+pc((a>>4)&(b&15)))&1
cnt=collections.Counter(); tot=0
def rref(k,n):
    for piv in itertools.combinations(range(n),k):
        free=[(i,c) for i,p in enumerate(piv) for c in range(p+1,n) if c not in piv]
        for bits in range(1<<len(free)):
            r=[1<<p for p in piv]
            for j,(i,c) in enumerate(free):
                if bits>>j&1: r[i]|=1<<c
            yield r
for r in rref(4,8):
    # rank of the 4x4 alternating matrix: 0, 2 or 4 (Pfaffian)
    m=[[sp(a,b) for b in r] for a in r]; pf=(m[0][1]&m[2][3])^(m[0][2]&m[1][3])^(m[0][3]&m[1][2]); rk=4 if pf else (2 if any(map(any,m)) else 0); cnt[rk]+=1; tot+=1
print("1. 4-dim subspaces of F_2^8:",tot,"by rank of the form:",dict(cnt)); assert tot==200787 and cnt[0]==2295
# 2. orbits of Z4-valued phase tables modulo quadratic forms, under GL(4,2) and negation (Burnside-free union by orbit sweep)
xs=range(16); pairs=[(1<<i|1<<j,i,j) for i in range(4) for j in range(i+1,4)]
def nf(k):
    k=[(v-k[0])%4 for v in k]; a=[k[1<<i] for i in range(4)]; k=[(k[x]-sum(a[i] for i in range(4) if x>>i&1))%4 for x in xs]
    for p,i,j in pairs:
        c=k[p]//2
        if c: k=[(k[x]-2*((x>>i)&(x>>j)&1))%4 for x in xs]
    return tuple(k)
gens=[]
def lin(cols):
    g=[0]*16
    for x in xs:
        for i in range(4):
            if x>>i&1: g[x]^=cols[i]
    return g
gens=[lin([3,2,4,8]),lin([2,4,8,1])]  # a transvection and a cyclic permutation generate GL(4,2); order checked next
seen={tuple(range(16))}; st=[tuple(range(16))]
while st:
    p=st.pop()
    for g in gens:
        q=tuple(g[p[x]] for x in xs)
        if q not in seen: seen.add(q); st.append(q)
print("2. group generated:",len(seen)); assert len(seen)==20160
free=[x for x in xs if pc(x)>=3]; fp=[p for p,_,_ in pairs]; classes=set()
for t in itertools.product(range(4),repeat=len(free)):
    for u in itertools.product(range(2),repeat=6):
        k=[0]*16
        for x,v in zip(free,t): k[x]=v
        for p,v in zip(fp,u): k[p]=v
        classes.add(tuple(k))
assert len(classes)==65536 and all(nf(k)==k for k in itertools.islice(classes,2000))
todo=set(classes); reps=[]; sizes=[]
with open('./orba.txt') as _f:
    K=[tuple(map(int,l.split()[:16])) for l in _f]
where={}
while todo:
    r=next(iter(todo)); orb={r}; st=[r]
    while st:
        k=st.pop()
        for c in [tuple(k[g[x]] for x in xs) for g in gens]+[tuple(-v%4 for v in k)]:
            c=nf(c)
            if c not in orb: orb.add(c); st.append(c)
    todo-=orb; reps.append(r); sizes.append(len(orb)); where[len(reps)-1]=[i for i,k in enumerate(K) if k in orb]
print("   classes 65536, orbits",len(reps),"sum of sizes",sum(sizes),"| orba.txt has exactly one representative in each orbit:",all(len(v)==1 for v in where.values())); assert len(reps)==59
# 3. tuples in S_3^4 under left, right multiplication, all permutations and inversion-transpose
S3=list(itertools.permutations(range(3))); mul=lambda a,b: tuple(a[b[i]] for i in range(3)); inv=lambda a: tuple(sorted(range(3),key=lambda i:a[i]))
T=set(itertools.product(S3,repeat=4)); n=0; s2=[]
while T:
    r=T.pop(); orb={r}; st=[r]
    while st:
        t=st.pop(); new=[tuple(mul(a,x) for x in t) for a in S3]+[tuple(mul(x,a) for x in t) for a in S3]+[tuple(t[i] for i in p) for p in itertools.permutations(range(4))]+[tuple(inv(x) for x in t)]
        for c in new:
            if c not in orb: orb.add(c); st.append(c)
    T-=orb; n+=1; s2.append(len(orb))
print("3. orbits on S_3^4 (with inversion):",n,"sizes",sorted(s2),"sum",sum(s2))
# 4. Lagrangians: total, transverse to U in (a), disjoint from U and U^perp in (b), (c)
lev={frozenset([0])}
for k in range(4):
    nx=set()
    for s in lev:
        d=set(s)
        for v in range(1,256):
            if v in d or any(sp(v,g) for g in s): continue
            t=s|{v^w for w in s}; d|=t; nx.add(frozenset(t))
    lev=nx
span=lambda g: frozenset([0]) if not g else frozenset(v^w for v in span(g[1:]) for w in (0,g[0]))
perp=lambda U: frozenset(v for v in range(256) if all(sp(v,u)==0 for u in U))
for nm,g in (('a',[16,32,64,128]),('b',[16,32,4,64]),('c',[1,2,16,32])):
    U=span(g); P=perp(U); assert len(U)==len(P)==16; print("4. case",nm,"Lagrangians disjoint from U\\0 and U^perp\\0:",sum(len(J&U)==1 and len(J&P)==1 for J in lev),"of",len(lev))
