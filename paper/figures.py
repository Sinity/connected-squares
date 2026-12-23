"""Checks the 58 squares of Theorem 2 and draws them. Writes list.tex and fig-ell.tex.
Run: python3 -I figures.py"""
from pathlib import Path
from itertools import combinations

ELL = [(1, 14, 21), (2, 12, 20), (3, 12, 22), (4, 15, 21), (5, 19, 21), (6, 19, 26), (7, 12, 25),
   (8, 17, 32), (9, 17, 40), (10, 14, 11), (11, 14, 0), (12, 0, 20), (13, 26, 40), (14, 25, 26),
   (15, 24, 11), (16, 39, 11), (17, 0, 32), (20, -6, 0), (26, 39, 27), (31, -6, -31),
   (39, 26, 53), (29, -29, 20), (51, -57, -31), (55, -29, 49), (84, -113, 20), (82, -57, -113),
   (56, -113, -36), (65, 65, 27), (77, -134, -113), (21, -134, -36), (119, -232, -15),
   (104, 26, 92), (98, -232, -113), (258, -232, 104), (166, 26, 196), (62, 130, 134),
   (424, -232, 362), (107, 130, 27), (45, 192, 134), (30, 25, -19), (152, 237, 27), (46, 55, -19),
   (197, 192, 179), (76, 25, -95), (410, 192, 376), (213, 389, 163), (136, 389, 27),
   (122, 101, -95), (302, 223, -275), (18, 25, -113), (180, 43, -275), (482, 43, -757),
   (644, -601, -757), (369, -601, -113), (530, -762, 256), (161, -762, 95), (691, -1453, 95),
   (852, -1453, -757)]

assert len({s for s, _, _ in ELL}) == len(ELL) == 58 and {s for s, _, _ in ELL} >= set(range(1, 18))
for (s, x, y), (t, u, v) in combinations(ELL, 2):
    assert x + s <= u or u + t <= x or y + s <= v or v + t <= y
for s, x, y in ELL:
    assert -1453 <= x <= 602 - s and -757 <= y <= 786 - s and (x + s <= 525 or y >= 163)
assert sum(s * s for s, _, _ in ELL) == 2055 * 1543 - 77 * 920
at = {s: (x, y) for s, x, y in ELL}
def segment(s, t):
    (x, y), (u, v) = at[s], at[t]
    dx, dy = min(x + s, u + t) - max(x, u), min(y + s, v + t) - max(y, v)
    return min(dx, dy) == 0 < max(dx, dy)
assert all(any(segment(s, t) for t in range(1, s)) for s in range(2, 18))

here = Path(__file__)
num = lambda n: f"$-${-n}" if n < 0 else str(n)
here.with_name("list.tex").write_text(";\n".join(rf"\mbox{{{s}\,@\,{num(x)},{num(y)}}}" for s, x, y in sorted(ELL)) + ".\n")
out = [r"\begin{tikzpicture}[x=.066mm,y=.066mm,line join=round]"]
for s, x, y in sorted(ELL, reverse=True):
    out.append(rf"\filldraw[draw=white,line width={min(.8, .15 + s / 300):.2f}pt,fill=jade!{80 if s < 18 else 18}] ({x},{y}) rectangle ++({s},{s});")
    if s > 100:
        out.append(rf"\node[text=ink,font=\sffamily\fontsize{{{min(11, s * .052):.1f}}}{{11}}\selectfont,inner sep=0pt] at ({x + s / 2},{y + s / 2}) {{{s}}};")
out += [r"\draw[clay,line width=.7pt] (-14,-6) rectangle (74,62);",
        r"\draw[clay,densely dashed,line width=.8pt] (525,-757) rectangle (602,163);", r"\end{tikzpicture}"]
here.with_name("fig-ell.tex").write_text("\n".join(out) + "\n")
print("58 squares: different, disjoint, fill the region, 1 to 17 connected along segments")
