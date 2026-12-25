# C6 rigorous upper bound: cover [0,0.3]x[0.005,0.5] by boxes; on each box fix (x,y) (from a float
# optimizer at the box centre -- any choice is valid since inf_{x,y} Psi <= Psi(x0,y0)) and bound
# Psi(kappa,omega;x0,y0) from above over the whole box with arb interval arithmetic:
#   Psi = H(k)/10 + k*D/10 + log2(1+y^20)/10 + log2 g(x) + w*E - 6H(w)
#   D = log2 nc(y) - log2(1+y^20),  E = -2 log2 y - 6 log2 x
# H is increasing on [0,1/2]  => H(k) <= H(k1), -6H(w) <= -6H(w0); linear terms: max at endpoints.
import os, sys, time, math
from fractions import Fraction as Fr
from flint import arb, ctx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c6_grid import Fx, Gy
ctx.prec = 160
LOG2 = arb(2).log()
C20 = [arb(math.comb(20, j)) for j in range(21)]
def lg2(a): return a.log() / LOG2
def Harb(p):  # p arb, 0<p<1
    return -(p*lg2(p) + (1-p)*lg2(1-p))
def q(fr):  # exact rational -> arb (dyadic endpoints are exact; others enclosed)
    return arb(fr.numerator) / arb(fr.denominator)
THR = float(sys.argv[1]) if len(sys.argv) > 1 else -0.005
def box_bound(k0, k1, w0, w1, x, y):
    xa, ya = arb(x), arb(y)   # floats -> exact arb
    x2 = xa*xa
    lg_g = lg2(1 + 15*x2 + 15*x2*x2 + x2*x2*x2)
    nc = sum(C20[j]*ya**j for j in range(1, 20))
    l1y = lg2(1 + ya**20)
    D = lg2(nc) - l1y
    E = -2*lg2(ya) - 6*lg2(xa)
    hk = Harb(q(k1)) if k1 > 0 else arb(0)
    kD = max_arb(q(k0)*D, q(k1)*D)
    wE = max_arb(q(w0)*E, q(w1)*E)
    return hk/10 + kD/10 + l1y/10 + lg_g + wE - 6*Harb(q(w0))
def max_arb(a, b):
    # upper bound of max: return whichever has larger upper endpoint (we only use .upper later)
    return a if a.upper() >= b.upper() else b
def upper(a): return float(a.upper())  # arb upper endpoint, rounded outward? use mid+rad check below
def cert_le(a, thr):
    # rigorous: a <= thr  iff  a.upper() <= thr ; arb.upper() returns an arb point; compare exactly in arb
    return (a.upper() < arb(thr))  # arb comparison: True only if certainly true
if __name__ == '__main__':
    t0 = time.time()
    K0, K1, W0, W1 = Fr(0), Fr(3, 10), Fr(5, 1000), Fr(1, 2)
    nk, nw = 30, 99
    stack = []
    for i in range(nk):
        for j in range(nw):
            stack.append((K0 + (K1-K0)*i/nk, K0 + (K1-K0)*(i+1)/nk, W0 + (W1-W0)*j/nw, W0 + (W1-W0)*(j+1)/nw, 0))
    accepted = 0; worst = -1e9; worst_box = None; maxdepth = 0; failed = []
    while stack:
        k0, k1, w0, w1, d = stack.pop()
        kc, wc = float((k0+k1)/2), float((w0+w1)/2)
        fx, x = Fx(wc)
        gy, y = Gy(kc, wc)
        if y == 0.0: y = math.exp(-60)
        b = box_bound(k0, k1, w0, w1, x, y)
        if cert_le(b, THR):
            accepted += 1
            ub = float(b.upper().mid()) + float(b.upper().rad())
            if ub > worst: worst, worst_box = ub, (float(k0), float(k1), float(w0), float(w1), x, y)
            maxdepth = max(maxdepth, d)
        elif d >= 40:
            failed.append((k0, k1, w0, w1)); 
        else:
            # split the dimension with larger effect: compare widths scaled (omega derivative ~ 10x kappa's)
            if (k1-k0) * 1 > (w1-w0) * 4:
                km = (k0+k1)/2; stack += [(k0, km, w0, w1, d+1), (km, k1, w0, w1, d+1)]
            else:
                wm = (w0+w1)/2; stack += [(k0, k1, w0, wm, d+1), (k0, k1, wm, w1, d+1)]
    print("threshold", THR)
    print("accepted boxes", accepted, "failed boxes", len(failed), "max depth", maxdepth)
    print("max certified upper bound over all boxes: %.7f" % worst, "box", worst_box)
    if failed: print("FAILED examples", [(float(a),float(b),float(c),float(e)) for a,b,c,e in failed[:5]])
    print("time %.1fs" % (time.time()-t0))
