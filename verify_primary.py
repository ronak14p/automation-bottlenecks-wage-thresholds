"""Independent symbolic identities and deterministic high-precision tests."""
import sympy as sp
from mpmath import mp
from pathlib import Path
mp.dps = 450
total = 0

def check(test, name):
    global total
    if not test:
        raise AssertionError(name)
    total += 1

def equal(u,v):
    check(sp.simplify(sp.together(u-v)) == 0, (u,v))

def close(u,v,tol='1e-75'):
    check(abs(u-v) <= mp.mpf(tol)*max(abs(u),abs(v),mp.mpf('1e-80')), (u,v))

C,L,a,b,r,t,z,d,k,sig = sp.symbols('C L a b r t z d k sig', positive=True)
q,e = 1-r,1-t
U,V = a*C**r,b*L**r
Y = (U+V)**(1/r)
for j,h in [(C,U),(L,V)]:
    equal(sp.diff(Y,j)*j/Y,h/(U+V))
equal(C*sp.diff(Y,C)+L*sp.diff(Y,L),Y)
equal(sp.diff(V/(U+V),C),-r*U*V/(C*(U+V)**2))
equal(sp.diff(Y/L*V/(U+V),C),q*(Y/L*V/(U+V))*U/((U+V)*C))
D = t**q*a+e**q*b
logw = q*sp.log(e)+q/r*sp.log(D)
score = q*((e-r)*z-e)/(r*e*(t*z+e))
equal(sp.diff(logw,t).subs(a,z*t*e**q/(e*t**q)),
      -q/e+q**2/r*(z-b)/(t*z+e*b))
equal(-q/e+q**2/r*(z-1)/(t*z+e),score)
equal(score.subs(z,e/(e-r)),0)
cd = sp.log(e)+t*(sp.log(a)-sp.log(t))+e*(sp.log(b)-sp.log(e))
equal(sp.diff(cd,t),sp.log(a)-sp.log(t)-sp.log(b)+sp.log(e)-1/e)
equal((-r/q).subs(r,1-1/sig),1-sig)
equal((q/r).subs(r,1-1/sig),1/(sig-1))
equal(a+b/(b/(d-a)),d)
equal((1-d)*C+k*(d/k*C),C)
equal((a-b)/k*k+b,a)
print("Symbolic identities",total)

M=mp.mpf
def model(C,L,A,H,t,sigma):
    q=1/sigma
    r=1-q
    e=1-t
    X=A*C/t
    Z=H*L/e
    if r==0:
        y=X**t*Z**e
        return y,e,e*y/L,t*y/C
    D=t*X**r+e*Z**r
    y=D**(1/r)
    return y,e*Z**r/D,H*(e*y/(H*L))**q,A*(t*y/(A*C))**q

def run(sigma):
    A,H,L=map(M,['1.7','0.8','2.3'])
    q=1/sigma
    r=1-q
    for t in map(M,['0.1','0.5','0.9']):
        e=1-t
        for C in map(M,['0.01','3','100','1e9']):
            y,S,w,R=model(C,L,A,H,t,sigma)
            close(w*L+R*C,y)
            close(S,w*L/y)
            close(model(3*C,3*L,A,H,t,sigma)[0],3*y)
            close(mp.diff(lambda u:model(u,L,A,H,t,sigma)[0],C),R)
            close(mp.diff(lambda u:model(C,u,A,H,t,sigma)[0],L),w)
            z=A*C*e/(t*H*L)
            actual=mp.diff(lambda u:mp.log(model(C,L,A,H,u,sigma)[2]),t)
            expected=q*((e-r)*z**r-e)/(r*e*(t*z**r+e)) if r else mp.log(z)-1/e
            close(actual,expected)
            if e>r:
                cutoff=(e/(e-r))**(1/r) if r else mp.exp(1/e)
                check((actual>0)==(z>cutoff),'sign')
                for factor in [M('.9'),M(1),M('1.1')]:
                    x=cutoff*factor*t*H*L/(A*e)
                    g=mp.diff(lambda u:mp.log(model(x,L,A,H,u,sigma)[2]),t)
                    check(abs(g)<M('1e-85') if factor==1 else (factor-1)*g>0,'root')
            else:
                check(actual<0,'no root')
            if not r:
                continue
            a=t**q*A**r
            b=(H*L)**r
            u=(e*C**(1-sigma))**q*b
            close(u,e**q*b/C**r)
            close(y/C,(a+u)**(1/r))
            close(S,u/(a+u))
            m=max(a,u)
            lo,hi=sorted([m**(1/r),(2*m)**(1/r)])
            check(u/(2*m)<=S<=u/m,'share bounds')
            check(lo<=y/C<=hi,'output bounds')
            check(b/L*(e*C*lo)**q<=w<=b/L*(e*C*hi)**q,'wage bounds')
            y2,S2,w2,_=model(2*C,L,A,H,t,sigma)
            check(y2>y and w2>w and r*(S-S2)>0,'monotonicity')
            if r<0:
                check(y<e**(q/r)*H*L,'ceiling')
        if not r:
            continue
        C=M('1e150')
        y,S,w,R=model(C,L,A,H,t,sigma)
        if r<0:
            close(y,e**(q/r)*H*L,'1e-30')
            close(w,e**(q/r)*H,'1e-30')
            close(S,1,'1e-30')
        else:
            close(S*C**r,e**q*b/a,'1e-30')
            close(w/C**q,e**q*b/L*(a**(1/r))**q,'1e-30')
        slope=a**(1/r)
        for factor in map(M,['.5','1','2']):
            k=M('.2')/(1+slope)
            d=factor*k*slope
            def step(x):
                return (1-d)*x+k*model(x,L,A,H,t,sigma)[0]
            if (factor-1)*r>0:
                root=(e**q*b/((d/k)**r-a))**(1/r)
                close(step(root),root)
                for x in [root/4,root*4]:
                    for _ in range(20):
                        nxt=step(x)
                        check(min(x,root)<nxt<max(x,root),'attraction')
                        x=nxt
            else:
                x=x0=M(1)
                for n in range(1,31):
                    nxt=step(x)
                    if r>0:
                        check(nxt>x and nxt>x0*(1+k*slope-d)**n,'AK')
                    else:
                        check(0<nxt<x,'decay')
                    x=nxt
    if not r:
        return
    C=M('1e320')
    for p in map(M,['.125','.25','.5','.75','.875','1','1.25']):
        # Construct the tiny residual directly, avoiding cancellation in 1-t.
        e=C**(-p)
        t=1-e
        D=t**q*(A*C)**r+e**q*(H*L)**r
        S=e**q*(H*L)**r/D
        y=D**(1/r)
        w=S*y/L
        if p<1-sigma:
            close(S,1,'1e-12')
            check(w>1e8,'dominance')
        elif p==1-sigma:
            close(S,(H*L)**r/(A**r+(H*L)**r),'1e-12')
            check(w>1e8,'balanced')
        else:
            close(y/C,A,'1e-12')
            check(S<M('1e-12'),'breach')
            close(w,H*(A*e*C/(H*L))**q,'1e-12')
            if p==1:
                close(w,H*(A/(H*L))**q,'1e-12')
            else:
                check(w>M('1e8') if p<1 else w<M('1e-8'),'corridor or collapse')
            if p>1:
                close(C*max(0,(2-w)/((1-S)*y/L)),2*L/A,'1e-8')
for sigma in map(M,['.25','.5','.75','1','1.5','2','4']):
    run(sigma)
    print('sigma',mp.nstr(sigma,4),'cumulative',total)
rows=[]
for sigma in map(M,['.5','2']):
    for p in map(M,['.25','.5','.75','1','1.25']):
        C=M('1e8')
        y,S,w,R=model(C,M(1),M(1),M(1),1-C**(-p),sigma)
        rate=max(M(0),(1-w)/(R*C))
        check(w+rate*R*C>=1-M('1e-80'),'floor')
        if rate:
            check(w+rate*M('.999')*R*C<1,'minimum')
        close(rate,max(M(0),(1-w)/((1-S)*y)))
        rows.append(' & '.join(f'{float(v):.5g}' for v in (sigma,p,S,w,y/C,rate))+r' \\')
table='\n'.join(rows)+'\n'
path=Path('numbers.tex')
if path.exists():
    check(path.read_text()==table,'printed table')
else:
    path.write_text(table)
    check(path.read_text()==table,'printed table')
print(table,end='')
print('PASS',total)
