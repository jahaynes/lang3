#!/usr/bin/env python3
# linear.py SEED COUNT DIR: programs with linear values, and functions that view them,
# in any order. What's used up is used up once, but what views it may come after.
import random, sys
PRE = '''import Collections.List (List(..)) qualified as L
import Core.Int qualified as I

Box a = Box a
Two a b = Two a b
linear T = E | N T Int T
linear H = H T (Int -> Int)
linear Q a = Q T a

class K a
    wrapK : (Int -> Int) -> a
    runK : a -> Int

W = W (Int -> Int)

instance K W
    wrapK g = W g
    runK w = view w of
        W g -> g 1

sum : view T -> Int
sum t = view t of
    E -> 0
    N l n r -> sum l + n + sum r

free : T -> ()
free t = open t of
    E -> ()
    N l n r ->
        free l
        free r

freeL : List T -> ()
freeL xs = open xs of
    Nil -> ()
    Cons x xt ->
        free x
        freeL xt

sumL : view List T -> Int
sumL xs = view xs of
    Nil -> 0
    Cons x xt -> sum x + sumL xt

runH : view H -> Int
runH h = view h of
    H t g -> sum t + g 1

freeH : H -> (Int -> Int)
freeH h = open h of
    H t g ->
        free t
        g

unBox : view Box a -> a
unBox b = view b of
    Box x -> x

unQ : view Q a -> a
unQ q = view q of
    Q t x -> x

peekQ : (view Q a, (view T, a) -> b) -> b
peekQ q f = view q of
    Q t x -> f t x

freeQ : Q a -> a
freeQ q = open q of
    Q t x ->
        free t
        x

swap : view Two a b -> Two b a
swap p = view p of
    Two x y -> Two y x

fst : view Two a b -> a
fst p = view p of
    Two x y -> x

app : (a -> b, a) -> b
app f x = f x

look : (view a, view a -> b) -> b
look x f = f x

later : (view List a, view a -> Int) -> (Int -> Int)
later xs m = view xs of
    Nil -> \\k. k
    Cons x xt -> \\k. m x + k

each : (view List a, view a -> b) -> List b
each xs f = view xs of
    Nil -> Nil
    Cons x xt -> Cons (f x) (each xt f)

heads : view List a -> Maybe a
heads xs = view xs of
    Nil -> Nothing
    Cons x xt -> Just x

orId : Maybe (Int -> Int) -> (Int -> Int)
orId m = view m of
    Nothing -> \\k. k
    Just g -> g

'''
F, LF, MF = 'Int -> Int', 'List (Int -> Int)', 'Maybe (Int -> Int)'
def generate(rng):
    generic = rng.random() < .35
    kclass = generic and rng.random() < .4
    pool, live, lines, n = [], [], [], [0]     # (name, type); live: linear, not used up
    LIN = {'T', 'H', 'List T', 'Q (Int -> Int)', 'Q Int'}
    def name():
        n[0] += 1; return 'x%d' % n[0]
    def add(e, t):
        v = name(); lines.append('let %s = %s' % (v, e))
        (live if t in LIN else pool).append((v, t)); return v
    def have(t, xs): return [v for v, u in xs if u == t]
    def use(t):                                  # an ordinary one
        vs = have(t, pool); return rng.choice(vs) if vs else None
    def eye(t):                                  # a linear one, to view
        vs = have(t, live); return rng.choice(vs) if vs else None
    def take(t):
        vs = have(t, live)
        if not vs: return None
        v = rng.choice(vs); live.remove((v, t)); return v
    def fun():                                   # a function, often one that views
        r = rng.random(); t, h, xs, g = eye('T'), eye('H'), eye('List T'), use(F)
        q = eye('Q (Int -> Int)')
        if t and r < .45: return '(\\k. sum %s + k)' % t
        if h and r < .55: return '(\\k. runH %s + k)' % h
        if xs and r < .65: return '(\\k. sumL %s + k)' % xs
        if q and r < .72: return '(\\k. app (unQ %s) k)' % q
        if g and r < .85: return rng.choice(['%s', '(\\k. %s (k + 1))']) % g
        return '(\\k. k + 1)'
    def o(fmt, t, *args):                        # an op, if there's all it needs
        if all(a is not None for a in args): add(fmt % args, t)
    def dead(k):
        lines.append(k)
    def step():
        A = 'a' if generic else F
        ops = [
          lambda: add('N E %d E' % rng.randrange(9), 'T'),
          lambda: add(fun(), F), lambda: add(fun(), F),
          lambda: add('Box %s' % fun(), 'Box F'),
          lambda: add('Two %s 1' % fun(), 'Two F'),
          lambda: add('Two %s %s' % (fun(), fun()), 'Two FF'),
          lambda: add('app (\\g. %s) %s' % (rng.choice(['g', '\\k. g k', '\\k. g 1 + k']), fun()), F),
          lambda: add('Cons %s Nil' % fun(), LF),
          lambda: o('unBox %s', F, use('Box F')), lambda: o('unBox %s', F, use('Box F')),
          lambda: o('fst %s', F, use('Two F')), lambda: o('fst (swap %s)', F, use('Two FF')),
          lambda: o('swap %s', 'Two FF', use('Two FF')),
          lambda: o('heads %s', MF, use(LF)), lambda: o('orId %s', F, use(MF)),
          lambda: o('%s 2', 'Int', use(F)), lambda: o('%s 2', 'Int', use(F)),
          lambda: o('sum %s', 'Int', eye('T')),
          lambda: o('look %s (\\t. sum t)', 'Int', eye('T')),
          lambda: o('look %s (\\t. \\k. k)', F, eye('T')),
          lambda: o('look %s (\\t. \\k. sum t + k)', F, eye('T')),
          lambda: o('later %s sum', F, eye('List T')), lambda: o('later %s sum', F, eye('List T')),
          lambda: o('each %s (\\t. sum t)', 'List Int', eye('List T')),
          lambda: o('each %s (\\t. %s)', LF, eye('List T'), fun()),
          lambda: o('unQ %s', F, eye('Q (Int -> Int)')),
          lambda: o('peekQ %s (\\t g. g)', F, eye('Q (Int -> Int)')),
          lambda: o('peekQ %s (\\t g. \\k. sum t + k)', F, eye('Q (Int -> Int)')),
          lambda: o('later (each %s (\\t. t)) sum', F, eye('List T')),
        ]
        g = fun()
        def H():
            f = fun(); t = take('T'); o('H %s %s', 'H', t, f if t else None)
        def Q():
            f = fun(); t = take('T'); o('Q %s %s', 'Q (Int -> Int)', t, f if t else None)
        def lst():
            t = take('T'); xs = take('List T') if t and rng.random() < .5 else 'Nil'
            o('Cons %s %s', 'List T', t, xs or 'Nil')
        def drop():
            if live: consume(rng.choice(live))
        ops += [H, Q, lst, drop, drop, drop, drop]
        if generic:
            ops += [lambda: add(('if True then wrapK %s else z' if kclass else 'wrap %s') % fun(), 'a')] * 3
            ops += [lambda: o('runK %s' if kclass else 'use %s', 'Int', use('a'))] * 3
            ops += [lambda: o('Box %s', 'Box a', use('a')), lambda: o('unBox %s', 'a', use('Box a')),
                    lambda: o('app (\\x. x) %s', 'a', use('a'))]
        rng.choice(ops)()
    def consume(vt):
        v, t = vt; live.remove(vt)
        if t == 'T': dead('free %s' % v)
        elif t == 'List T': dead('freeL %s' % v)
        elif t == 'H': add('freeH %s' % v, F)
        else: add('freeQ %s' % v, F)
    add('N E 5 E', 'T')
    for _ in range(rng.randrange(5, 14)): step()
    while live: consume(rng.choice(live))
    for _ in range(rng.randrange(1, 4)):         # and then what's left is used
        o('%s 3', 'Int', use(F))
        if generic: o('runK %s' if kclass else 'use %s', 'Int', use('a'))
        o('app (unBox %s) 1', 'Int', use('Box F'))
    lines.append(' + '.join(['1'] + have('Int', pool)))
    if kclass: sig, ps, call = 'f : K a => a -> Int', 'z', 'f (W (\\k. k))'
    elif generic: sig, ps, call = 'f : ((Int -> Int) -> a, a -> Int) -> Int', 'wrap use', 'f (\\g. g) (\\g. g 1)'
    else: sig, ps, call = 'f : Int -> Int', 'n', 'f 1'
    return PRE + sig + '\nf ' + ps + ' =\n' + ''.join('    %s\n' % l for l in lines) + '\nmain () = putLine (I.toDecimal (%s))\n' % call

seed, count, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
for k in range(seed, seed + count):
    p = '%s/lin%d.l3' % (out, k)
    open(p, 'w').write(generate(random.Random(k)))
