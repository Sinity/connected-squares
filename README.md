# The small squares cannot stay together

[Paper (PDF)](paper/connected-squares.pdf) · [Statements: `Check.lean`](Check.lean) · [Proof](ConnectedSquares/Main.lean) · [Hexagon 2612.06334](https://hexagonmath.org/2612.06334) · [Diderot](https://projectdiderot.com/papers/40972a56-49f7-492b-84b0-b17041c073fe)

The plane can be tiled with exactly one square of each side 1, 2, 3, … Frederick and James Henle proved this in 2008. In [2015](https://www.squaring.net/sq/stp/113.pdf#page=16) they asked whether such a tiling can keep its small squares together, so that for every *n* the squares 1, …, *n* form a connected set. It cannot.

**Theorem.** If the squares of sides 1, …, 25 occur in a tiling of the plane by squares with parallel
sides and different integer side lengths, then for some n ≤ 25 the squares 1, …, n are not
connected, even if touching at a corner counts.

`Check.lean` states the theorem in plain terms, with two corollaries: contact along segments, and the
union of the squares as a subset of the plane. It also prints the axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the other direction, 1, …, *n* can be connected for every *n* ≤ 17 in one tiling (Theorem 2 of the paper). [`ConnectedSquares/Example.lean`](ConnectedSquares/Example.lean) checks 58 different squares that fill an L-shaped region and in which each of the squares 2, …, 17 shares a segment with a smaller one. That this region can be completed to a tiling of the plane follows from Lemma 2.2 of Henle and Henle and is not formalized here.

## Proof

1. `Reduction.lean`: rounding down all coordinates keeps the tiling and all contacts, so integer
   positions are enough. By symmetry the square 2 has two positions relative to the square 1.
2. `Checker.lean`: the function `run` checks a refutation of a partial placement. It follows
   free corners, keeps a lower bound for the side of the tile at each of them, and
   tries every position of the next square.
3. `Sound.lean`: every rule of `run` is a lemma about tilings.
4. `Data/`, `Pieces.lean`: 1,277 certificates, checked by evaluation in the kernel.

## Checking it

```sh
lake exe cache get
lake build          # prints the axiom report from Check.lean
```

Lean and Mathlib are pinned at 4.37.1. The build takes about 7 minutes and 2 GB of memory after Mathlib is available, or twice as long on a busy machine. We built the project from a fresh clone on our own machine. Comparator and independent proof checkers other than Lean's own kernel have not been run yet.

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

Sinity directed the project. Anthropic Claude agents found the arguments, wrote the programs, the Lean proof and the paper, and checked each other's work. No human mathematical review is claimed.

The whole repository, including the paper, is licensed under Apache-2.0 (`LICENSE`). The paper is also available under CC BY 4.0 (`NOTICE`).
