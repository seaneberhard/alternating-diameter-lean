"""Independent arithmetic checks for the group argument with the revised terminal budget. Python 3.11+, no packages."""
from decimal import Decimal as D, getcontext, localcontext

if not __debug__:
    raise RuntimeError("run without -O")
getcontext().prec = 95

def row(s):
    return tuple(map(D, s.split()))

def minuslog(x):
    # The logarithm of x in (0, 1] is rounded correctly in nearest-even.
    # The upward neighbour is an upper bound for the negative logarithm.
    return (-x.ln()).next_plus()

def trace(s,y):
    if y<=D('.0711'):
        return max(D('1.65'),s+minuslog(y)-minuslog(D('.0711')))+D('2.263300')+D('.5')+D('1e-85')
    for a,e in [('.1','2.072840'),('.1099','2.018025'),('.1179','1.976355'),('.1319','1.908199'),('.1559','1.801690')]:
        if y==D(a):return max(D('1.65'),s)+D(e)+D('.5')
    assert y>=D('.1808')
    return s+minuslog(y)+D('.5')+D('1e-85')

def analytic():
    limit=D('4.5819')
    assert D('4.5817')<D('4.5818')<limit<D('4.582')
    assert D('4.0819')+D('.5')==limit
    assert trace(D('1.1485'),D('.037'))<D('4.565')
    assert trace(D('1.89'),D('.10'))<D('4.48')
    for st in ['1.11 .535 .0699 4.56','1.75 .805 .28 4.56']:
        u,b,y,c=row(st)
        assert y<=D('.28') and y<2*(min(b,D('.6401'))-D('.00002'))-1
        price=trace(u+1-b+D('2.734494')*y,y)
        print('fixed letters',u,price.quantize(D('.000000001')))
        assert price<c<limit
    assert D('.535')+D('1.21') < D('1.75')
    assert D('.55')+D('.535') < D('1.11')
    assert 2*D('.511')-D('.023')<D('.9995')

def blocks():

    assert D('.993') + D('.007') == 1
    assert 2-D('1.994') + D('.993') == D('.999') < 1
    assert D('.037') < D('.039') < D('.04')
    assert D('1.994')-D('.0035')/(D('.044')-D('.04')) > D('1.012')
    assert D('.044') < D('.0445') < D('.045')
    assert D('1.994')-D('1.9954') < -D('.0012') < -D('.001')
    assert D('.0005')*4000>1
    assert D('1.994')/2 < D('.998') < D('1.003')
    assert D('1.012')-D('1.003')>D('.007')
    assert D('.007')/D('1.994') > D('.003')
    assert D('.003')*10000 > 19
    x = D('.9999')*D('3.999')-1
    assert x == D('2.9986001') > D('2.997') > D('2.996') > D('1.9954')+1
    assert x-1 > D('1.9965') > D('1.9964')
    assert D('2.9954')-D('1.9964') < D('.9993')
    assert D('.9993') + D('.0001') < 1
    assert D('1.09')+D('.037') < D('1.13')
    assert D('.10') < D('.065')+D('.039')
    assert D('.065')+D('.045') < D('.20')

    rows = [
        '0 1.071 1.072 .665 .397 1.611 .28 4.56 .0675',
        '.0675 .936 .937 .628 .317 1.562 .2559 4.56 .1475',
        '.1475 .776 .777 .617 .241 1.532 .2339 4.56 .2235',
        '.2235 .624 .625 .593 .19 1.434 .1859 4.56 .2745',
        '.2745 .522 .523 .578 .159 1.364 .1559 4.56 .3055',
        '.3055 .460 .461 .566 .137 1.322 .1319 4.56 .3275',
        '.3275 .416 .417 .559 .123 1.292 .1179 4.56 .3415',
        '.3415 .388 .389 .555 .115 1.272 .1099 4.56 .3495',
        '0 .042 .043 .539 .082 .960 0 0 .3825',
    ]
    prev=D(0)
    for st in rows:
        gamma,s,p,b,d,z,y,cap,nxt = row(st)
        if y:assert gamma==prev and s>2*(D('.535')-gamma)
        assert s+D('.001')==p and s>D('.037')
        assert z == p+2*(b-d)+D('.003')
        aux = p+D('.20')+D('.535')
        if y:
            assert y<=D('.28') and y<2*(min(b,D('.6401'))-D('.00002'))-1
            fixed = trace(z+1-b+D('2.734494')*y,y)
            assert min(aux,z)>=D('1.11')
            assert fixed < cap < D('4.5819') and trace(aux+D('2.734494')*y,y)<D('4.51')
            print('overlap',s,'fixed price',fixed.quantize(D('.000000001')),'next',nxt)
        else: assert max(aux,z)<D('1.11') and b>D('.535')
        assert 2*b-d <= D('.997') < D('.998') and b>D('.535')
        assert p+D('.535') < z-D('.001')
        assert max(z-D('.002'),p+D('.10'))+D('.10') < D('1.84')
        assert D('.4645')-d == nxt
        prev=nxt
    assert D('.157')>2*(D('.535')-D('.4645'))

def separation():
    assert 4**1000 < 9**631
    assert D('3.155')<4
    assert D('.4645')+D('.535')==D('.9995')
    assert D('.082')+D('.535')-D('.4645') <= D('.160')
    assert D('.115')+D('.535')<D('.652')
    assert D('.805')-D('.4645')<1-D('.652')
    assert 2*D('.511')-D('.023') < D('.9995')
    w,l,g,h=D('.511'),D('.4889'),D('.535'),D('.488')
    assert 2*w-D('.023')==h+w==D('.999')<1
    assert w-h==D('.023')<D('.03')
    assert 1-D('.023')>g
    assert D('1.09')<D('1.091')<D('1.092')<D('1.11')
    assert l+w==D('.9999')<1 and l+2*D('.03')<4
    block=w-l
    assert block==D('.0221') and 2*block==D('.0442')<D('.045')
    assert w+block==D('.5331')<D('.558')
    assert 2*block+D('.023')==D('.0672')
    assert h-block==D('.4659') and 2*(h-block)-g==D('.3968')>D('.348')
    assert g-D('.348')<1-D('.558') and g+D('.558')==D('1.093')<D('1.1')
    assert 1+D('.045')<D('1.11') and block+D('.023')+w<1
    for st in ('.388 .115 .959','.157 .115 .728','.042 .160 .793'):
        tau,delta,cap=row(st)
        assert D('.037') < tau <= D('.388')
        assert tau+delta < D('.55')
        assert 1-delta>D('.805')
        assert tau+D('6.65')*delta <= D('1.153') < D('1.21')
        assert tau+4*delta+D('.111') <= cap < D('1.09')

def final_volume():
    v,fix,vol,ab,short,orders,first=37,535,1130,1088,1090,1210,1110
    assert short+v<vol and short<first and short<orders
    # log_9(2) < 79/250 = .316, so Glasby's asymptotic loss is below .192.
    assert 2**250 < 9**79
    assert 2*(250+5*79)*v < 250*192
    for s in (388,157):
     for tau,delta in ((s,115),(42,160)):
      assert tau>v
      assert delta+v<2000
      select=tau+4*delta+3*v
      assert select<=959<short
      isolate=tau+4*v
      assert isolate<=536<ab
      derived=isolate+192
      assert derived<=728<min(ab,short,orders)
      whole=derived+v+fix
      if tau<=157:
       assert derived<=497 and whole<=1069<ab
      else:
       assert 2*fix-929==141<157
       assert 2*fix+929 < 2000
      print('s, tau, delta, selection, isolation, last derived, final =',
            s,tau,delta,select,isolate,derived,whole if tau<=157 else 'restart')
    print('All exact inequalities passed')
    

if __name__=='__main__':
    analytic()
    blocks()
    separation()
    final_volume()
    print('Part II numerical checks passed')
