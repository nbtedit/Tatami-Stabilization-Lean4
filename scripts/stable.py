"""Exact tatami counts from the four corners. Only Python's standard library."""
from collections import Counter
from itertools import product

def corner(c, s):
    k = max(c-s, s-1-c)
    return (k+1)//2, k//2  # number of monomers, number of binary choices

def models(m,d,n):
    """Yield (x*2, y*2, H/V, vortex, exponent) for the single turn."""
    w = n+d
    # Every contributing c satisfies |c| <= 2m+1.
    R = range(-2*m-1, 2*m+2)
    for a,b,h in product(R,R,(0,1)):
        u,v = w-b,a
        e = (u+v)%2
        parts = [corner(c,s) for c,s in [(a,h^e),(d-a,h^e),(b,h),(d-b,h)]]
        if sum(p for p,_ in parts) + e == m:
            yield u+v,u-v,'H' if h else 'V',e,sum(f for _,f in parts)

def stable(m,d):
    """Coefficient by convolution, independent of n. For odd d and odd m return 0."""
    if d%2 and m%2:
        return 0
    def pair(s):
        counts = Counter()
        for c in range(-2*m-1,2*m+2):
            j,f = corner(c,s)
            k,g = corner(d-c,s)
            if j+k<=m:
                counts[j+k] += 1<<(f+g)
        return counts
    A,B = pair(0),pair(1)
    def conv(X,Y,j):
        return sum(X[i]*Y[j-i] for i in range(j+1))
    val = conv(A,A,m)+conv(B,B,m)+2*conv(A,B,m-1)
    assert val%(1+d%2)==0
    return val//(1+d%2)

if __name__ == '__main__':
    print('m \\ d', *('%8d'%i for i in range(9)))
    for m in range(1,9):
        print('%5d'%m,*('%8d'%stable(m,d) for d in range(9)))
