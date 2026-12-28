"""Three-vertex regression cases for nonuniqueness.pdf. Run without -O.

A negative case is a refutation of Omega, not a failed assertion.
The case at the end must reject a collision with a reserved letter.
"""
import review_formula as s
from random import Random
rng=Random(979)
def upset(n):
    F=s.Frame(n)
    return F.top ^ F.above(rng.getrandbits(1<<n) & F.top)
forms=s.B+['p','*','0','s','k','g','l','u','^c','^h','^d','^D2']+[s.arrow('p',s.or2('p','*')),s.arrow('g','*'),s.and2('D1','*'),s.or2('flag','p'),s.arrow('*','*'),s.and2('s','s'),s.or2('^c','*')]
count=bad=0
for f in forms:
    n=3
    m,_,_=s.literal_marks(f)
    for i in range(3):
        v={p:upset(n) for p in s.B+list(m.values())+['s','k','g','l','u','p','^c','^h','^d','^D2']}
        v.update({'c':4,'d':0,'h':0})
        root,out=s.product_example(f,n,v)
        count+=1
        bad+=int(out)
print("tested all tags, repeated marks, ordinary and hatted inputs on 3 data vertices",count,"cases",bad,"negative")
assert count == 126
assert set(s.labels).issubset({s.label(t) for t in forms})
try:
  s.product_example(s.and2('h','g'),2,{'c':4})
  raise ValueError('freshness test absent')
except AssertionError as err:
  assert 'Reserved' in str(err)
print("control clash rejected")
