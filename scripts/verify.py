"""Independent small-board comparison and explicit constructions for tatami.

Rows of a board string start at the bottom. 'v' marks the lower cell
of a vertical domino, '^' the upper cell, and 'o' a monomer.
"""
from collections import Counter
from itertools import product
from enumerate_tatami import tiles, features, show
from stable import stable, models
import argparse


def check(a,n,w,m):
    assert len(a)==n*w and a.count('o')==m
    for i,c in enumerate(a):
        y,x=divmod(i,w)
        if c=='o': continue
        dx,dy,opposite={'>':(1,0,'<'),'<':(-1,0,'>'),'v':(0,1,'^'),'^':(0,-1,'v')}[c]
        assert 0<=x+dx<w and 0<=y+dy<n and a[i+dx+w*dy]==opposite
    for y in range(n-1):
        for x in range(w-1):
            i=x+y*w
            assert a[i] in '>v' or a[i+w]=='>' or a[i+1]=='v'


def path_range(n,w,t):
    return max(-t,t+1), min(2*n+t,2*w-t-1)


def edge(a,w,p,t):
    """Place the edge from layer p to p+1 on {t,t+1}."""
    x,y=(p+t)//2,(p-t-1)//2
    h=(p+t)%2
    i=y*w+x
    j=i+(1 if h else w)
    assert 0<=i<j<len(a) and a[i]==a[j]=='o'
    a[i],a[j]='><' if h else 'v^'


def sharp(m,d):
    """The two vertical turns in Sharp.md."""
    assert d>=1 and m>=1 and m*d%2==0
    n=m+d+2+d%2
    w=n+d
    P=d+d%2+1
    a=['o']*(n*w)
    for t in range(-n,w):
        for p in range(*path_range(n,w,t)):
            if p<P:
                if t%2: continue
                bit=t>=0
            elif p<2*n-2:
                if t%2==0: continue
                bit=t < -1 or t>=P-1
            else:
                if t%2: continue
                bit=t<d
            if bit==(p+t)%2: edge(a,w,p,t)
    a=''.join(a)
    check(a,n,w,m)
    ell=P//2
    assert set(features(a,w))=={('V',ell,ell+1),('V',ell+n-1,n-ell-1)}
    return a


def one(n,w,model):
    """All tilings with the specified turning point, via paths and corner flips."""
    X,Y,kind,e,f=model
    u,v=(X+Y)//2,(X-Y)//2
    alpha=(u-1+(kind=='H'))%2
    forced=['o']*(n*w)
    free=[]
    for t in range(-n,w):
        A,Z=path_range(n,w,t)
        before=t%2==alpha
        if A<=u<=Z:
            bit=(t>=v) if before else (t<v)
            for p in (range(A,u) if before else range(u,Z)):
                if bit==(p+t)%2: edge(forced,w,p,t)
        elif (Z<u)==before and Z>A:
            assert (Z-A)%2==0
            free.append((t,A,Z))
    for pick in product(range(2),repeat=len(free)):
        a=forced[:]
        for (t,A,Z),shift in zip(free,pick):
            for p in range(A+shift,Z,2): edge(a,w,p,t)
        # Find empty interfaces directly on the constructed normalized board.
        counts=Counter(x+y+1 for y in range(n) for x in range(w) if a[y*w+x] in '>v')
        groups=[]
        for p in range(2,n-1):
            for far in (False,True):
                if counts[n+w-1-p if far else p]: continue
                strip=[y*w+x for y in range(n) for x in range(w)
                       if (n+w-1-x-y if far else x+y+1) in (p-1,p)]
                groups.append(strip)
        assert len(free)+len(groups)==f
        for flips in product(range(2),repeat=len(groups)):
            b=a[:]
            for strip,flip in zip(groups,flips):
                if not flip: continue
                horizontal=any(a[i]=='>' for i in strip)
                step=w if horizontal else 1
                for i in strip: b[i]='o'
                group=set(strip)
                for i in strip:
                    if i+step in group and (horizontal or i%w+1<w):
                        b[i],b[i+step]='v^' if horizontal else '><'
            yield ''.join(b)


def verify(slow=False):
    cases=boards=0
    for m in range(1,6 if slow else 5):
        for d in range(6):
            if m*d%2: continue
            n0=m+d+2+d%2
            for n in range(n0,n0+5):
                w=n+d
                if n> (12 if slow else 9) or n*w%2!=m%2: continue
                generated=set()
                for model in models(m,d,n):
                    for a in one(n,w,model):
                        check(a,n,w,m)
                        assert a not in generated
                        generated.add(a)
                direct=set(tiles(n,w,m))
                for a in direct: check(a,n,w,m)
                assert generated=={a for a in direct if len(features(a,w))==1}
                assert len(generated)==stable(m,d)
                if n==n0 and d:
                    assert sharp(m,d) in direct-generated
                else:
                    assert direct==generated
                cases+=1
                boards+=len(direct)
    print('Exact set comparison:',cases,'rooms,',boards,'tilings')
    count=0
    for m in range(1,25):
        for d in range(1,25):
            if m*d%2==0:
                sharp(m,d)
                count+=1
    print('Two-turn witnesses:',count)
    for n in range(5,11):
        q=Counter(len(features(a,n+1)) for a in tiles(n,n+1,2))
        print(f'{n}x{n+1}: {q[1]} + {q[2]} = {sum(q.values())}')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O so that all tiling checks are active.")
    parser=argparse.ArgumentParser()
    parser.add_argument('--slow',action='store_true')
    parser.add_argument('--show',nargs=2,type=int,metavar=('M','D'))
    args=parser.parse_args()
    if args.show:
        m,d=args.show
        show(sharp(m,d),m+2*d+2+d%2)
    else:
        verify(args.slow)
