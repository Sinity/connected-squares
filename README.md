# The small squares cannot stay together

[Paper (PDF)](paper/connected-squares.pdf) · [Statements with proofs: `Check.lean`](Check.lean) · [Statements only: `Challenge.lean`](Challenge.lean) · [Provenance](formalization.yaml) · [Hexagon 2612.06334](https://hexagonmath.org/2612.06334) · [Diderot](https://projectdiderot.com/papers/86f27b44-e474-49a6-bf80-5d44a7e58c04)

Diderot has version 2 of the paper, Hexagon version 1 until version 2 appears there.

The plane can be tiled with exactly one square of each side 1, 2, 3, … Frederick and James Henle proved this in 2008. In [2015](https://www.squaring.net/sq/stp/113.pdf#page=16) they asked whether such a tiling can keep its small squares together, so that for every *n* the squares 1, …, *n* form a connected set. It cannot.

**Theorem 1.** If the squares of sides 1, …, 25 occur in a tiling of the plane by squares with parallel
sides and different integer side lengths, then for some n ≤ 25 the squares 1, …, n are not
connected, even if touching at a corner counts.

**Theorem 2.** There is a tiling of the plane with exactly one square of each side 1, 2, 3, … in which, for every
*n* ≤ 17, the squares 1, …, *n* are connected along segments of positive length.

So the largest *n* for which 1, …, *k* can be connected for all *k* ≤ *n* in one tiling lies between 17 and 24. Both theorems are proved completely in Lean.

## What Lean checks

`Check.lean` states the theorems in plain terms, with Mathlib definitions only, and prints the axioms (`propext`, `Classical.choice`, `Quot.sound`). All names are in the namespace `ConnectedPrefixes`.

| Lean name | Statement |
|---|---|
| `not_connected` | Theorem 1. The squares have sides parallel to the axes, different positive integer sides and arbitrary real positions, and they tile the whole plane. The sides 1, …, 25 occur; larger sides may be missing. Two squares are in contact if they have a common point. |
| `not_connected_by_segments` | The same if contact means a common segment of positive length. |
| `union_not_connected` | The same for the union of the squares 1, …, *n* as a subset of the plane. |
| `seventeen_connected` | Theorem 2. All corners of the tiling have integer coordinates. |

## Proof

Theorem 1, in `ConnectedSquares/`:

1. `Reduction.lean`: rounding down all coordinates keeps the tiling and all contacts, so integer
   positions are enough. By symmetry the square 2 has two positions relative to the square 1.
2. `Checker.lean`: the function `run` checks a refutation of a partial placement. It follows
   free corners, keeps a lower bound for the side of the tile at each of them, and
   tries every position of the next square.
3. `Sound.lean`: every rule of `run` is a lemma about tilings.
4. `Data/`, `Pieces.lean`: 1,277 certificates, checked by evaluation in the kernel.

Theorem 2:

1. `ConnectedSquares/Example.lean`: 58 different squares, among them 1, …, 17, fill an L-shaped region, and each of the squares 2, …, 17 shares a segment with a smaller one.
2. `ConnectedPlane/Notch.lean`: rounds of four larger squares keep this shape and make the missing corner large. Then the filling lemma of [One square of each size](https://github.com/Sinity/one-square-of-each-size) fills it with new different squares, and the region is a rectangle.
3. `ConnectedPlane/Plane.lean`: four large rectangles go round this rectangle like a pinwheel. They are filled in the same way, with the smallest unused square among the new ones. Infinitely many steps fill the plane.

The filling lemma is in `SquareTilings/` and `ConsecutiveSquares.lean`, copied without changes from that project (see [NOTICE](NOTICE)).

## Checking it

```sh
lake exe cache get
lake build                                 # prints the axiom report from Check.lean
lake comparator --config comparator.json   # Challenge.lean against Check.lean
```

Lean and Mathlib are pinned at 4.37.1, and every file is a Lean module. The build takes about 8 minutes and 4 GB of memory after Mathlib is available. We built the project from a fresh clone in an empty directory on our own machine. Comparator compared `Challenge.lean` with `Check.lean` and accepted all four theorems with Lean's own kernel. The independent checkers NanoDa and con-ron accepted the same four, with everything they depend on. All these runs were made on our own machine.

The certificates are included. They can be generated again:

```sh
g++ -O2 -o certificates scripts/certificates.cc
./certificates 25 5000 pieces.txt
python3 scripts/write_pieces.py pieces.txt ConnectedSquares 10
```

`python3 paper/figures.py` checks the 58 squares once more, without Lean, and draws Figure 3 of the paper. To build the paper, run `pdflatex connected-squares.tex` twice in `paper/`.

## Related projects

- [One square of each size](https://github.com/Sinity/one-square-of-each-size): one square of each side 1, 2, 3, … tiles a quarter-plane and a half-plane.
- [More tilings by different squares](https://github.com/Sinity/more-square-tilings): unbounded regions, prescribed multiplicities, surfaces, and the squares 1, …, *n* in a small square.
- [Every triangle twice](https://github.com/Sinity/triangle-tilings): the plane tiled by equilateral triangles of sides 1, 2, 3, …, each side exactly twice.
- [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares): for every large *n* the squares 1, …, *n* can be split into at least two groups, each of at least two squares that tile a rectangle.
- [Odd tiles in a perfect squared square](https://github.com/Sinity/odd-tiles): if the sides have gcd 1, at least eight tiles are odd, and at least nine if the side of the square is odd.
- [The tile gcd of perfect squared squares](https://github.com/Sinity/tile-gcd): deleting up to seven tiles never changes the gcd of the sides.

## Contributions

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. The filling lemma rests on the project [Consecutive squares in disjoint rectangles](https://github.com/Sinity/consecutive-squares), where OpenAI Codex and Claude agents developed the mathematics and Codex agents wrote the Lean proof, which adapts files from [Left to Solve](https://lefttosolve.com). No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
