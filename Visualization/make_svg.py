#!/usr/bin/env python3
"""Writes thomson-17-minimizer.svg: the minimizer for 17 points, rotating about its fivefold axis.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. It shows the configuration `X h` of `Showcase.lean` at the
height h = 0.609557599055481, which is the height of the minimizer rounded to fifteen places. The
configuration is mapped to itself by the rotation of 72 degrees about the vertical axis, so the animation
only stores a turn of 72 degrees and repeats it: every point then stands where its image stood, and the
picture is the same. Between the stored positions the browser interpolates. The program uses the standard
library of Python only. It follows the program of the same name in the repository for 15 points.
"""
import itertools
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
H = 0.609557599055481                    # the height of the upper pentagon, rounded to fifteen places
ENERGY = "106.050"                       # the minimal energy, rounded


def ring(z, phi, j):
    """`ring` of Showcase.lean: the corner `j` of the regular pentagon at the height `z`, turned by `phi`."""
    a = phi + 2 * math.pi * j / 5
    r = math.sqrt(1 - z * z)
    return (r * math.cos(a), r * math.sin(a), z)


# The points `X h` of Showcase.lean in the order of their labels: the two poles, the upper pentagon, the
# lower pentagon, and the pentagon on the equator. The third coordinate axis is the fivefold axis.
X0 = ([(0.0, 0.0, 1.0), (0.0, 0.0, -1.0)]
      + [ring(H, 0.0, j) for j in range(5)]
      + [ring(-H, 0.0, j) for j in range(5)]
      + [ring(0.0, math.pi / 5, j) for j in range(5)])
N = len(X0)
assert N == 17
POLES = [0, 1]                           # the two poles
OUTER = list(range(2, 12))               # the upper and the lower pentagon
MIDDLE = list(range(12, 17))             # the pentagon on the equator
# the energy of these points is the minimal energy of the theorem, up to the rounding
assert abs(sum(1 / math.dist(p, q) for p, q in itertools.combinations(X0, 2)) - 106.0504048286187) < 1e-10


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def unit(a):
    n = math.sqrt(dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


def permutation(images):
    """The permutation of the points that a map of the configuration to itself induces, or None."""
    perm = []
    for q in images:
        j = min(range(N), key=lambda t: math.dist(q, X0[t]))
        if math.dist(q, X0[j]) > 1e-9:
            return None
        perm.append(j)
    return perm if sorted(perm) == list(range(N)) else None


def rotate_z(p):
    """The rotation by 72 degrees about the third axis."""
    c, s = math.cos(2 * math.pi / 5), math.sin(2 * math.pi / 5)
    return (c * p[0] - s * p[1], s * p[0] + c * p[1], p[2])


def mirror_y(p):
    """The reflection in the plane through the axis and the first corner of the upper pentagon."""
    return (p[0], -p[1], p[2])


def mirror_z(p):
    """The reflection in the plane of the equator."""
    return (p[0], p[1], -p[2])


# The three maps generate the twenty symmetries. They map the configuration to itself, and they permute
# the points as the order of the labels says.
FIFTH = permutation([rotate_z(p) for p in X0])
SIDE = permutation([mirror_y(p) for p in X0])
FLIP = permutation([mirror_z(p) for p in X0])
assert FIFTH == [0, 1, 3, 4, 5, 6, 2, 8, 9, 10, 11, 7, 13, 14, 15, 16, 12]
assert SIDE == [0, 1, 2, 6, 5, 4, 3, 7, 11, 10, 9, 8, 16, 15, 14, 13, 12]
assert FLIP == [1, 0, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16]


def orbit(i):
    out = set()
    for k in (i, FLIP[i]):
        for _ in range(5):
            out.add(k)
            k = FIFTH[k]
    return frozenset(out)


ORBIT = [orbit(i) for i in range(N)]
assert ORBIT[0] == frozenset(POLES) and ORBIT[2] == frozenset(OUTER) and ORBIT[12] == frozenset(MIDDLE)
assert all(SIDE[i] in ORBIT[i] for i in range(N))
assert all(abs(X0[i][2]) == 1 for i in POLES)
assert all(0.60 < abs(X0[i][2]) < 0.61 for i in OUTER)
assert all(abs(X0[i][2]) < 1e-10 for i in MIDDLE)

BODY = X0                                # the axis of the rotation is the third coordinate axis


def vertices(theta):
    """The 17 points after a rotation by `theta` about the axis."""
    c, s = math.cos(theta), math.sin(theta)
    return [(c * x - s * y, s * x + c * y, z) for x, y, z in BODY]


FACES = []                               # the 30 triangles of the convex hull, outward orientation
for a, b, c in itertools.combinations(range(N), 3):
    nrm = cross(sub(X0[b], X0[a]), sub(X0[c], X0[a]))
    side = [dot(nrm, sub(X0[q], X0[a])) for q in range(N) if q not in (a, b, c)]
    if all(x < -1e-9 for x in side):
        FACES.append((a, b, c))
    elif all(x > 1e-9 for x in side):
        FACES.append((a, c, b))
# the theorem counts 30 faces with three points: five at each pole, ten with two corners in the upper or in
# the lower pentagon and one on the equator, and ten with one such corner and two on the equator
assert len(FACES) == 30
assert sorted(sorted((i in POLES, i in OUTER, i in MIDDLE) for i in f) for f in FACES) == sorted(
    10 * [sorted([(True, False, False), (False, True, False), (False, True, False)])]
    + 10 * [sorted([(False, True, False), (False, True, False), (False, False, True)])]
    + 10 * [sorted([(False, True, False), (False, False, True), (False, False, True)])])

EDGES = []                               # (i, j, kind): the 45 edges
for i, j in sorted({tuple(sorted((f[k], f[(k + 1) % 3]))) for f in FACES for k in range(3)}):
    same = ORBIT[i] == ORBIT[j]
    EDGES.append((i, j, "outer" if same and i in OUTER else "middle" if same and i in MIDDLE else "side"))
assert len(EDGES) == 45                  # the theorem counts 45 faces with two points
# the coloured edges are the sides of the three pentagons
assert sum(kind == "outer" for _, _, kind in EDGES) == 10 and sum(kind == "middle" for _, _, kind in EDGES) == 5


# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY, RAD = 228, 212, 160              # the centre and the radius of the sphere in the picture
DIST = 6.0                               # the distance of the camera from the centre
ELEV = math.radians(19)                  # its elevation
START = math.radians(10)                 # the rotation of the first picture
BALL = 0.058                             # the radius of a point, in units of the sphere
STEPS = 36                               # stored positions per 72 degrees: every 2 degrees
DUR = "9s"                               # the time of a turn of 72 degrees

PAGE, INK, INK2, MUTED = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69"
BLUE, GREEN, NEUTRAL = "#2a78d6", "#149a6b", "#d6842d"
EDGE, FACE, TINT, RIM = "#6f6e68", "#6a7f9e", "#8794a8", "#5b6b84"
COLOR = {i: (BLUE if i in POLES else NEUTRAL if i in MIDDLE else GREEN) for i in range(N)}
GRAD = {NEUTRAL: "n", BLUE: "b", GREEN: "g"}

FOCAL = RAD * math.sqrt(DIST * DIST - 1)                     # the sphere has the radius RAD
CAM = (math.cos(ELEV), 0.0, math.sin(ELEV))                  # the direction to the camera
RIGHT = (0.0, 1.0, 0.0)
UPV = (-math.sin(ELEV), 0.0, math.cos(ELEV))
LIGHT = (0.45, -0.55, 0.70)                                  # the direction to the light
LIGHT = tuple(c / math.sqrt(sum(x * x for x in LIGHT)) for c in LIGHT)


def smooth(x, lo, hi):
    t = min(1.0, max(0.0, (x - lo) / (hi - lo)))
    return t * t * (3 - 2 * t)


def project(p):
    """The place of a point in the picture, and the scale of lengths at this point."""
    s = FOCAL / (DIST - dot(p, CAM))
    return CX + s * dot(p, RIGHT), CY - s * dot(p, UPV), s


def frame(theta):
    """Everything that the picture shows for one rotation."""
    pts = vertices(theta)
    eye = tuple(DIST * c for c in CAM)
    xy = [project(p) for p in pts]
    # a point is in front if it lies on the side of the sphere that the camera sees
    front = [smooth(dot(p, CAM) - 1 / DIST, -0.035, 0.035) for p in pts]
    facing, shade = [], []
    for a, b, c in FACES:
        n = unit(cross(sub(pts[b], pts[a]), sub(pts[c], pts[a])))
        assert all(dot(n, sub(q, pts[a])) < 1e-9 for q in pts), "the faces are not the convex hull"
        centre = tuple((pts[a][k] + pts[b][k] + pts[c][k]) / 3 for k in range(3))
        facing.append(dot(n, unit(sub(eye, centre))))
        shade.append(max(0.0, dot(n, LIGHT)))
    return pts, xy, front, facing, shade


FRAMES = [frame(START + j * 2 * math.pi / (5 * STEPS)) for j in range(STEPS + 1)]


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def animate(attr, values):
    """An attribute with its first value, and the animation if the value changes."""
    if all(v == values[0] for v in values):
        return f' {attr}="{values[0]}"', ""
    return (f' {attr}="{values[0]}"',
            f'<animate attributeName="{attr}" dur="{DUR}" repeatCount="indefinite" values="{";".join(values)}"/>')


def element(tag, static, animated):
    attrs, anims = "", ""
    for attr, values in animated:
        a, b = animate(attr, values)
        attrs += a
        anims += b
    return f"<{tag}{static}{attrs}>{anims}</{tag}>" if anims else f"<{tag}{static}{attrs}/>"


def mix(color, other, t):
    a = [int(color[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(other[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def faces():
    out = []
    for f, (a, b, c) in enumerate(FACES):
        pts = [" ".join(f"{num(fr[1][i][0])},{num(fr[1][i][1])}" for i in (a, b, c)) for fr in FRAMES]
        # a face that looks at the camera is shaded by the light, a face on the far side is faint
        op = [num(0.035 + smooth(fr[3][f], -0.04, 0.04) * (0.025 + 0.095 * fr[4][f]), 3) for fr in FRAMES]
        out.append(element("polygon", "", [("points", pts), ("fill-opacity", op)]))
    return out


def edges():
    out = []
    adjacent = {}
    for f, tri in enumerate(FACES):
        for i in range(3):
            adjacent.setdefault(frozenset((tri[i], tri[(i + 1) % 3])), []).append(f)
    for a, b, kind in EDGES:
        fa = adjacent[frozenset((a, b))]
        assert len(fa) == 2
        ds, ops = [], []
        for pts, xy, front, facing, shade in FRAMES:
            (x1, y1, s1), (x2, y2, s2) = xy[a], xy[b]
            # the edge ends at the surfaces of its two points
            length = math.hypot(x2 - x1, y2 - y1)
            ux, uy = (x2 - x1) / length, (y2 - y1) / length
            t1, t2 = BALL * s1 * 0.92, BALL * s2 * 0.92
            ds.append(f"M{num(x1 + ux * t1)} {num(y1 + uy * t1)}L{num(x2 - ux * t2)} {num(y2 - uy * t2)}")
            # an edge is in front if one of its two faces looks at the camera
            vis = smooth(max(facing[fa[0]], facing[fa[1]]), -0.04, 0.04)
            ops.append(num(0.22 + 0.7 * vis, 2))
        cls = {"outer": ' class="l"', "middle": ' class="m"', "side": ""}[kind]
        out.append(element("path", cls, [("d", ds), ("stroke-opacity", ops)]))
    return out


def points(layer):
    """The points of the far side (`layer` 0) or of the near side (`layer` 1).

    A point of the far side is drawn in a paler colour, as if seen through haze, and it is opaque. While
    a point passes the outline of the sphere, its near copy fades in over its far copy."""
    out = []
    for i in range(N):
        near = [fr[2][i] for fr in FRAMES]
        if layer:
            op = [num(v, 2) for v in near]
        else:
            op = ["1" if v < 0.98 else "0" for v in near]
        if all(v == "0" for v in op):
            continue
        cx = [num(fr[1][i][0]) for fr in FRAMES]
        cy = [num(fr[1][i][1]) for fr in FRAMES]
        r = [num(BALL * fr[1][i][2], 2) for fr in FRAMES]
        grad = GRAD[COLOR[i]] + ("" if layer else "f")
        out.append(element("circle", f' fill="url(#{grad})"', [("cx", cx), ("cy", cy), ("r", r), ("opacity", op)]))
    return out


HAZE = "#e7e8ea"                         # the colour towards which the far side fades


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops)
            + "</radialGradient>")


TX = 506                                 # the left edge of the text


def legend(y, color, text):
    return (f'<circle cx="{TX + 6}" cy="{y - 5}" r="5.5" fill="url(#{GRAD[color]})"/>'
            f'<text x="{TX + 23}" y="{y}">{text}</text>')


def check_loop():
    """After 72 degrees the picture is the first picture: every point stands where its partner stood."""
    first, last = FRAMES[0], FRAMES[-1]
    tol = 1e-6
    for i in range(N):
        j = FIFTH[i]
        assert COLOR[i] == COLOR[j]
        assert all(abs(u - v) < tol for u, v in zip(last[1][i], first[1][j]))
        assert abs(last[2][i] - first[2][j]) < tol
    index = {frozenset(f): k for k, f in enumerate(FACES)}
    for f, tri in enumerate(FACES):
        g = index[frozenset(FIFTH[i] for i in tri)]
        assert abs(last[3][f] - first[3][g]) < tol and abs(last[4][f] - first[4][g]) < tol
    kinds = {frozenset((i, j)): kind for i, j, kind in EDGES}
    for (i, j), kind in list(kinds.items()):
        assert kinds[frozenset((FIFTH[i], FIFTH[j]))] == kind


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" '
        f'font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 17 points: a polyhedron with 30 triangular faces</title>',
        '<desc id="d">Seventeen points on the unit sphere, rotating about the fivefold axis of their symmetry '
        'group of twenty elements: the two poles, a regular pentagon above and one below the equator, and a '
        'regular pentagon on the equator that is turned by 36 degrees. '
        f'Its Coulomb energy {ENERGY} is the minimum for 17 points.</desc>',
        "<defs>",
        gradient("b", BLUE), gradient("g", GREEN), gradient("n", NEUTRAL),
        gradient("bf", BLUE, 0.52), gradient("gf", GREEN, 0.52), gradient("nf", NEUTRAL, 0.52),
        f'<radialGradient id="glass"><stop offset="0" stop-color="{TINT}" stop-opacity=".02"/>'
        f'<stop offset=".7" stop-color="{TINT}" stop-opacity=".05"/>'
        f'<stop offset=".92" stop-color="{RIM}" stop-opacity=".13"/>'
        f'<stop offset="1" stop-color="{RIM}" stop-opacity=".34"/></radialGradient>',
        '<radialGradient id="shine"><stop offset="0" stop-color="#fff" stop-opacity=".75"/>'
        '<stop offset=".5" stop-color="#fff" stop-opacity=".22"/>'
        '<stop offset="1" stop-color="#fff" stop-opacity="0"/></radialGradient>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".19"/>'
        '<stop offset=".6" stop-color="#141a2a" stop-opacity=".06"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>',
        "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" '
        'stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="{CY + RAD + 25}" rx="{round(RAD * 0.8)}" ry="14" fill="url(#shadow)"/>',
        f'<circle cx="{CX}" cy="{CY}" r="{RAD}" fill="url(#glass)" stroke="{RIM}" stroke-opacity=".28"/>',
        "<g>", *points(0), "</g>",
        f'<g fill="{FACE}">', *faces(), "</g>",
        f'<g fill="none" stroke="{EDGE}" stroke-width="1.4" stroke-linecap="round">',
        f"<style>.l{{stroke:{GREEN};stroke-width:2.1}}.m{{stroke:{NEUTRAL};stroke-width:2.1}}</style>",
        *edges(), "</g>",
        "<g>", *points(1), "</g>",
        f'<ellipse cx="{CX - 64}" cy="{CY - 86}" rx="54" ry="29" transform="rotate(-38 {CX - 64} {CY - 86})" '
        'fill="url(#shine)"/>',
        # the text, in the manner of the page lukasliehr.github.io/energy-minimization
        f'<text x="{TX}" y="92" font-size="13" fill="{MUTED}">Thomson problem for 17 points</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35">'
        f'<tspan x="{TX}" y="124">Polyhedron with</tspan><tspan x="{TX}" y="152">30 triangular faces</tspan></text>',
        f'<g font-size="14" fill="{INK2}">',
        legend(196, BLUE, "The two poles"),
        legend(224, GREEN, "Two pentagons, above and below"),
        legend(252, NEUTRAL, "A pentagon on the equator, turned by 36°"),
        "</g>",
        f'<line x1="{TX}" y1="280" x2="{W - 44}" y2="280" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="310" font-size="12" fill="{MUTED}">Minimal Coulomb energy</text>',
        f'<text x="{TX}" y="344" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">{ENERGY}</text>',
        "</svg>",
    ]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "thomson-17-minimizer.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
