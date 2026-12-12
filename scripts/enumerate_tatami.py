"""Small-board reference search. Place the first vacant cell, testing each vertex."""
from collections import Counter

def tiles(n, w, m):
    a = ['.'] * (w*n)
    def go(t,left):
        while t<w*n:
            if t>=w+1 and t%w and a[t-w-1] not in '>v' and a[t-w]!='v' and a[t-1]!='>':
                return
            if a[t]=='.':
                break
            t+=1
        else:
            if not left: yield ''.join(a)
            return
        if t%w+1<w and a[t+1]=='.':
            a[t],a[t+1]='>','<'
            yield from go(t+1,left)
            a[t+1]='.'
        if t >= w and t%w+1<w and a[t-w] not in '>v' and a[t-w+1]!='v':
            a[t]='.'
            return
        if t+w<w*n:
            a[t],a[t+w]='v','^'
            yield from go(t+1,left)
            a[t+w]='.'
        if left:
            a[t]='o'
            yield from go(t+1,left-1)
        a[t]='.'
    yield from go(0,m)

def features(a,w):
    z=[]
    for i,c in enumerate(a):
        y,x=divmod(i,w)
        if c=='>' and i+w<len(a) and a[i+w]=='>': z.append(('H',x+1,y+1))
        if c=='v' and x+1<w and a[i+1]=='v': z.append(('V',x+1,y+1))
        if c=='o' and 0<x<w-1 and w<=i<len(a)-w: z.append(('O',x+.5,y+.5))
    return tuple(z)

def show(a,w):
    print(*[a[i:i+w] for i in range(0,len(a),w)],sep='\n')

