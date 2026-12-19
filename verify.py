"""Exact, standard-library checks. Lists here are in chronological order."""
from fractions import Fraction as F
from functools import cache
from itertools import product, permutations
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
Z, O, H = F(0), F(1), F(1, 2)

def law(*pairs):
    d = tuple((F(x), F(w)) for x, w in pairs)
    assert sum(w for _, w in d) == 1 and all(w > 0 for _, w in d)
    return d

def mean(d, f):
    return sum((w*f(x) for x, w in d), Z)

@cache
def iron(d):
    menu = sorted(x for x, _ in d)
    menu.append(menu[-1]+1)
    Q = {p: mean(d, lambda x: int(x >= p)) for p in menu}
    R = {p: p*Q[p] for p in menu}
    def slope(p, r):
        return (R[p]-R[r])/(Q[p]-Q[r])
    def score(x):
        return max(min(slope(p, r) for r in menu if r > x) for p in menu if p <= x)
    s = tuple((score(x), w) for x, w in d)
    assert sorted(sx for sx, _ in s) == [sx for sx, _ in s]
    for p in menu:
        assert R[p] <= mean(d, lambda x: score(x)*int(x >= p))
    for t in {Z, F(1, 3), F(13), *(x for x, _ in s)}:
        profits = {p: R[p]-t*Q[p] for p in menu}
        val = max(profits.values())
        assert val == mean(s, lambda x: max(Z, x-t))
        opts = [p for p in menu if profits[p] == val]
        for weak, p in [(True,min(opts)),(False,max(opts))]:
            assert all((x>=p) == (score(x)>=t if weak else score(x)>t) for x,_ in d)
            assert R[p] == mean(d,lambda x: score(x)*int(x>=p))
    return s

@cache
def opt(L, k):
    return sum((prod(w for _,w in xs)*sum(sorted((x for x,_ in xs if x>0),reverse=True)[:k],Z)
                for xs in product(*L)),Z)

@cache
def auction(D, k):
    # Recompute revenue directly from critical bids on every support profile.
    S = tuple(map(iron,D))
    def win(ix):
        active = [i for i,j in enumerate(ix) if S[i][j][0] > 0]
        return sorted(active,key=lambda i: (-S[i][ix[i]][0],i))[:k]
    revenue = Z
    for ix in product(*(range(len(d)) for d in D)):
        price = Z
        for i in win(ix):
            ok = [i in win(ix[:i]+(j,)+ix[i+1:]) for j in range(len(D[i]))]
            assert sorted(ok) == ok
            price += D[i][ok.index(True)][0]
        revenue += price*prod(d[j][1] for d,j in zip(D,ix))
    assert revenue == opt(S,k)
    return revenue

def gate(x,t,b):
    return b if x==t else F(x>t)

@cache
def terms(d,t,b):
    q = mean(d,lambda x:gate(x,t,b))
    e = mean(d,lambda x:x*gate(x,t,b))
    v = mean(d,lambda x:max(Z,x-t))
    assert e == q*t+v
    return q,e,v

def posted(d,t,b):
    sale = rev = Z
    for coin,weak in [(b,True),(1-b,False)]:
        yes = [x for (x,_),(s,_) in zip(d,iron(d)) if (s>=t if weak else s>t)]
        if yes:
            p = min(yes)
            prob = mean(d,lambda x:int(x>=p))
            sale += coin*prob
            rev += coin*p*prob
    assert (sale,rev) == terms(iron(d),t,b)[:2]
    return sale,rev

@cache
def evaluate(L,k,t,b):
    dist = [O]
    revenue = rent = extra = regret = Z
    for i,d in enumerate(L):
        q,e,v = terms(d,t,b)
        reach = sum(dist[:k],Z)
        revenue += reach*e
        rent += reach*v
        extra += v
        rem = L[i+1:]
        for j,prob in enumerate(dist[:k]):
            c = k-j
            loss = opt(L[i:],c)-(1-q)*opt(rem,c)-q*opt(rem,c-1)-e
            assert loss>=0
            regret += prob*loss
        dist = [x*(1-q)+y*q for x,y in zip(dist+[Z],[Z]+dist)]
    n = len(L)
    u = sum(dist[:k],Z)
    m = sum((min(i,k)*p for i,p in enumerate(dist)),Z)
    var = sum(((min(i,k)-m)**2*p for i,p in enumerate(dist)),Z)
    assert sum(dist)==1 and revenue == t*m+rent and rent>=u*extra
    assert n*var<=n*m-m*m and (1-u)*(k-m)**2<=u*var
    assert revenue+regret == opt(L,k) <= k*t+extra
    if k and m<=k*u:
        assert 2*u>=1 and n*k*(1-u)**3<=u*u*(n-k*(1-u))
        if k>=2:
            assert u>=rate(n,k)>H
        if t==0 or m==k*u:
            assert revenue>=u*opt(L,k)
    return revenue,u,m,extra,dist

def rate(n,k):
    return H+F(n*(k-2)+k,6*n*k+12*n+2*k)

def check(L,k,t,b):
    v,u,m,x,_ = evaluate(L,k,t,b)
    w,a,s,_,_ = evaluate(L,k+1,t,b)
    assert t*(1-a)<=w-v<=t*(1-a)+(1-u)*x and s-m==1-a
    for i in range(len(L)-1):
        M = L[:i]+(L[i+1],L[i])+L[i+2:]
        dist = evaluate(L[:i],k,t,b)[-1]
        q,e,_ = terms(L[i],t,b)
        r,f,_ = terms(L[i+1],t,b)
        assert v-evaluate(M,k,t,b)[0] == (dist[k-1] if k<=len(dist) else 0)*(r*e-q*f)

def certify(n,k):
    # Upper dyadic bracket on stockout, with a rational one-sided certificate.
    lo,hi = Z,H
    def test(z):
        return (1-z)**2*(n-k*z)<=n*k*z**3
    assert test(hi) and not test(lo)
    for _ in range(32):
        mid=(lo+hi)/2
        if test(mid):
            hi=mid
        else:
            lo=mid
    assert test(hi) and not test(lo)
    return 1-hi

def decimal(x):
    q=round(x*10**6)
    return f"{q//10**6}.{q%10**6:06d}"

def figure(name,labels,curves,base,ticks):
    out=[r"\begin{tikzpicture}[x=1cm,y=1cm,font=\footnotesize]"]
    def X(i):
        return F(12*i,len(labels)-1)
    def Y(v):
        return (v-base)*10
    for v in ticks:
        y=decimal(Y(v))
        out.append(r"\draw[ink!16] (0,"+y+") -- (12,"+y+r");\node[left,ink] at (0,"+y+") {"+decimal(v)[:4]+"};")
    for i,label in enumerate(labels):
        out.append(r"\node[below,ink] at ("+decimal(X(i))+",-0.05) {"+str(label)+"};")
    for color,values in curves:
        points=["("+decimal(X(i))+","+decimal(Y(v))+")" for i,v in enumerate(values)]
        out.append(r"\draw["+color+",line width=1pt] "+" -- ".join(points)+";")
        for pt in points:
            out.append(r"\fill["+color+"] "+pt+" circle (1.8pt);")
    out.append(r"\end{tikzpicture}")
    (ROOT/name).write_text("\n".join(out)+"\n")

def bracket(L,k):
    def gap(t,b):
        _,a,m,_,_=evaluate(L,k,t,b)
        return m-k*a
    if gap(Z,Z)<=0:
        return Z,Z,Z
    for t in sorted({x for d in L for x,_ in d if x>0}):
        if gap(t,Z)<=0:
            lo,hi=Z,O
            assert gap(t,hi)>0
            for _ in range(12):
                mid=(lo+hi)/2
                if gap(t,mid)<=0:
                    lo=mid
                else:
                    hi=mid
            assert gap(t,lo)<=0<gap(t,hi) and hi-lo==F(1,4096)
            return t,lo,hi
    raise AssertionError("Support scan failed")

def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    sure=law((1,1))
    irregular=law((1,H),(2,F(1,6)),(8,F(1,3)))
    buyers=(sure,law((0,F(3,4)),(4,F(1,4))),irregular,law((2,F(2,3)),(5,F(1,3))))
    print("Irregular scores:",", ".join(str(x) for x,_ in iron(irregular)))
    count=policies=0
    for n in range(1,4):
        for D in product(buyers,repeat=n):
            S=tuple(map(iron,D))
            for k in range(1,n+1):
                rev=auction(D,k)
                count+=1
                for L in (D,S):
                    t0,lo,hi=bracket(L,k)
                    assert bracket(L[::-1],k)==(t0,lo,hi)
                    assert evaluate(L,n,Z,Z)[0]==opt(L,n)
                    for t,b in [(Z,Z),(O,H),(F(2),O),(F(4),F(1,3)),(opt(L,1)/2,O)]:
                        check(L,k,t,b)
                        if k==1 and t==opt(L,1)/2:
                            assert evaluate(L,1,t,b)[0]>=t
                        if L==S:
                            for d in D:
                                posted(d,t,b)
                            assert evaluate(L,k,t,b)[0]<=rev
                        policies+=1
    print(f"PASS {count} critical-payment auctions, {policies} welfare and revenue policies")
    L=(sure,law((2,1)))
    t,lo,hi=bracket(L,2)
    assert t==1 and lo<F(1,3)<hi
    val,a,m,_,_=evaluate(L,2,t,F(1,3))
    assert m==2*a==F(4,3) and val==F(7,3)
    print("PASS 456 balance brackets and reversals, abundant stock, exact tie b=1/3")
    print("PASS moments, decomposition, regret, swaps, capacity, ironing, offer implementation")
    labels=[2**i for i in range(1,10)]
    ratios=[]
    for j in labels:
        p=F(1,j)
        rare=law((0,1-p),(j,p))
        D=(sure,rare)
        assert opt(D,1)==auction(D,1)==2-p
        for L in (D,tuple(map(iron,D))):
            assert evaluate(L,1,O,O)[0]==1
            assert evaluate(L[::-1],1,O,O)[0]==2-p
        ratios.append(1/(2-p))
    figure("witness.tex",labels,[("copper",ratios),("sea",[O]*len(labels))],H,[F(j,10) for j in range(5,11)])
    ks=[2,3,4,6,8,12,16,24,32,48,64]
    bounds=[certify(64,k) for k in ks]
    figure("bounds.tex",ks,[("sea",bounds),("copper",[rate(64,k) for k in ks])],H,[F(j,10) for j in range(5,9)])
    print("PASS witness endpoints",ratios[0],ratios[-1])
    print("PASS n=64 dyadic guarantees",", ".join(f"k={k} {decimal(x)}" for k,x in zip(ks,bounds)))
    demo=(sure,buyers[1],irregular)
    for k in [1,2,3]:
        vals=[evaluate(tuple(map(iron,D)),k,O,O)[0] for D in permutations(demo)]
        print(f"Menu example k={k} optimal={auction(demo,k)} min={min(vals)} max={max(vals)}")
    print("PASS deterministic TikZ sources")
if __name__ == "__main__":
    main()
