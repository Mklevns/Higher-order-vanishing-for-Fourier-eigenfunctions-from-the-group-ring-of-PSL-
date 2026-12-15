"""Exact H=3 minus-parity relation-ideal quotient, using tagged Farey boundaries."""
if not __debug__:
    raise SystemExit("Run without -O: this script's checks are assert statements.")
import csv
from itertools import combinations, product
from pathlib import Path

from sympy import SparseMatrix
import unimodular_kernel_search as search
from cert_extract import integer_system

ring = search.QuadraticRing(5)


def scale(s, x):
    return (s*x[0], s*x[1])


def det(a, b, c, d):
    u, v = ring.mul(a, d)
    x, y = ring.mul(b, c)
    return u-x, v-y


def right_ratio(g, r):
    """g r^{-1}, for determinant-one matrices."""
    a, b, c, d = g
    e, f, h, k = r
    return (det(a,b,h,k), det(b,a,f,e), det(c,d,h,k), det(d,c,f,e))


def cusp(x, y):
    # These are primitive columns of a unimodular integral matrix.
    return (-x, -y) if y < 0 or (y == 0 and x < 0) else (x, y)


def boundary_matrix(mats):
    representatives = []
    row_ids = {}
    entries = {}
    for j, g in enumerate(mats):
        for tag, r in enumerate(representatives):
            h = right_ratio(g, r)
            if all(v == 0 for _, v in h):
                break
        else:
            tag = len(representatives)
            representatives.append(g)
            h = right_ratio(g, g)
        (a,_), (b,_), (c,_), (d,_) = h
        assert a*d-b*c == 1
        for point, sign in ((cusp(d,-c), 1), (cusp(-b,a), -1)):
            key = tag, point
            i = row_ids.setdefault(key, len(row_ids))
            entries[i,j] = 2*sign  # D((1-S)g) = 2 D(g)
    return SparseMatrix(len(row_ids), len(mats), entries), len(representatives)


def exact_box_edges():
    # max of the embedding absolute values is (|2u+v| + sqrt(5)|v|)/2.
    box = []
    for u, v in product(range(-5,6), range(-2,3)):
        t = 6-abs(2*u+v)
        if t >= 0 and t*t >= 5*v*v:
            box.append((u,v))
    vertices = sorted({search.canon_vec(c,d) for c,d in product(box,repeat=2)
                       if c != (0,0) or d != (0,0)})
    edges = []
    for i,j in combinations(range(len(vertices)),2):
        n = det(*vertices[i], *vertices[j])
        if n in ((1,0),(-1,0)):
            edges.append((i,j,n[0]))
    return vertices, edges


def control(path, mats):
    lookup = {}
    for j, (a,b,c,d) in enumerate(mats):
        for sign in (1,-1):
            lookup[tuple(scale(sign,x) for x in (a,b,c,d))] = (j,1)
            lookup[tuple(scale(sign,x) for x in (scale(-1,c),scale(-1,d),a,b))] = (j,-1)
    weights = {}
    with path.open() as stream:
        for row in csv.reader(stream):
            if not row or row[0].startswith("#") or row[0] == "coefficient":
                continue
            entries = list(map(int, row[1:9]))
            mat = tuple(zip(entries[::2], entries[1::2]))
            j, sign = lookup[mat]
            assert (j,0) not in weights
            weights[j,0] = sign*int(row[0])
    return SparseMatrix(len(mats),1,weights)


def main():
    vertices, edges = exact_box_edges()
    core = search.k_core_prune(len(vertices), edges, 3)
    rows, cols = integer_system(ring,vertices,core,'order2',-1)
    moments = SparseMatrix(rows,len(core),{(i,j):v for j,col in enumerate(cols)
                                           for i,v in col.items()})
    mats = [tuple(scale(-s,x) for x in vertices[j])+vertices[i] for i,j,s in core]
    boundary, tags = boundary_matrix(mats)
    basis = SparseMatrix.hstack(*moments.nullspace())
    image = boundary*basis
    rank = image.to_DM().rank()
    stacked_rank = moments.col_join(boundary).to_DM().rank()
    assert rank == stacked_rank - (len(core)-basis.cols)
    print(f'edges={len(edges)}, core={len(core)}, moments={moments.shape}, kernel={basis.cols}')
    print(f'cosets={tags}, cusp rows={boundary.rows}, stacked rank={stacked_rank}')
    print(f'escaping={rank}, trapped={basis.cols-rank}')
    directory = Path(__file__).resolve().parents[1]/'certificates'
    for stem, should_escape in [('H2_order2_epsminus',False),
                                ('H3_order2_epsminus_nonmanin',True),
                                ('H3_order2_epsminus_fullcuspidal',True)]:
        v = control(directory / f'cert_D5_{stem}.csv',mats)
        assert (moments*v).is_zero_matrix
        nnz = (boundary*v).nnz()
        assert bool(nnz) == should_escape
        print(stem, 'nonzero tagged cusp coefficients:', nnz)


if __name__ == '__main__':
    main()
