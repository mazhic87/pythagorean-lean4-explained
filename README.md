# The Pythagorean Theorem in Lean 4, Explained for Humans

A self-contained, zero-`sorry`, zero-custom-axiom formal proof of the Pythagorean theorem in Lean 4, paired with a plain-English walkthrough mapped directly to the code and a beginner guide to how Lean works.

## 1. Quick Verification

- **Lean version:** `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](./lean-toolchain))
- **Mathlib version:** None required (this repository has zero external dependencies so anyone can verify it locally in seconds without downloading a multi-gigabyte Mathlib cache; see Section 3 for how Mathlib fits into the wider Lean ecosystem).
- **Exact check command:**

```bash
lake build
```

You can also check the file directly with the Lean compiler:

```bash
lean Pythagorean.lean
```

When compiled, the final `#print axioms` lines verify that both `Euclidean2D.pythagorean_vectors` and `Euclidean2D.pythagorean_triangle` depend on zero custom axioms and zero `sorryAx` placeholders (pure constructive proof terms checked directly by Lean's kernel).

## 2. Plain-English Walkthrough (Mapped Step by Step to `Pythagorean.lean`)

In high-school geometry, the Pythagorean theorem says: if a triangle $ABC$ has a right angle at corner $A$, then the square of the hypotenuse $BC$ equals the sum of the squares of the two legs $AB$ and $AC$:

$$|BC|^2 = |AB|^2 + |AC|^2$$

Why work with squared lengths instead of square roots? Because squaring removes square roots while keeping the exact same geometric statement, and it works cleanly in coordinates over any number system that obeys standard addition and multiplication rules.

Here is how each piece of [`Pythagorean.lean`](./Pythagorean.lean) builds the proof from scratch:

### Setting Up Coordinates and Geometry

1. **`CommRing` (lines 14 to 42):** We define a minimal `CommRing` typeclass listing the ordinary rules of arithmetic: addition and multiplication are commutative and associative, multiplication distributes over addition, and every number has a negative. By proving the theorem for any `CommRing R`, the exact same proof works for integers, rational numbers, and real numbers. We then instantiate `CommRing Int` directly from Lean's built-in integer lemmas.
2. **`Vec2`, `Vec2.sub`, `Vec2.dot`, `Vec2.normSq`, `distSq` (lines 45 to 67):**
   - A point or vector in the 2D plane is a pair `(x, y)` (`structure Vec2`).
   - The displacement vector from point `p` to point `q` is `q - p = (q.x - p.x, q.y - p.y)` (`Vec2.sub`).
   - The dot product of `u = (u.x, u.y)` and `v = (v.x, v.y)` is `u.x * v.x + u.y * v.y` (`Vec2.dot`).
   - The squared length of a vector is its dot product with itself: `u.x^2 + u.y^2` (`Vec2.normSq`), so `distSq p q` is the exact squared Euclidean distance `(q.x - p.x)^2 + (q.y - p.y)^2`.
3. **`Perp` and `RightAngleAt` (lines 70 to 77):**
   - Two vectors meet at a 90-degree angle precisely when their dot product is zero (`Vec2.dot u v = 0`).
   - A triangle `A B C` has a right angle at `A` when its two legs `B - A` and `C - A` are perpendicular (`RightAngleAt A B C`).

### Step 1: Scalar Algebra Helpers

4. **`neg_add` and `rearrange4`:** Two clean reusable lemmas prove `-(p + q) = (-p) + (-q)` and `(a + b) + (c + d) = (a + c) + (b + d)` straight from associativity, commutativity, and additive inverses.
5. **`sq_sub_expand`:** Expands the square of a difference, `(a - b)^2 = a^2 + b^2 - 2ab` (written as `(a * a + b * b) + -(a * b + a * b)` so we do not even need the constant `2`). Every rewrite (`rw`) applies one named ring law: rewrite subtraction as adding a negative, apply right and left distributivity, simplify negative signs, and regroup terms in a `calc` chain.
6. **`sub_sub_sub_cancel`:** Proves `(c - a) - (b - a) = c - b`. Geometrically, shifting both endpoints of a segment by the same origin `a` leaves the displacement between them unchanged.

### Step 2: The Coordinate Law of Cosines

7. **`normSq_sub`:** Applies `sq_sub_expand` to both the `x` coordinate and the `y` coordinate of `v - u`, then regroups the terms using `rearrange4`:
   - The `v.x^2 + v.y^2` terms combine into `normSq v`.
   - The `u.x^2 + u.y^2` terms combine into `normSq u`.
   - The cross terms `-(u.x * v.x + u.x * v.x) + -(u.y * v.y + u.y * v.y)` combine into `-(dot u v + dot u v)`.
   - Result: `‖v - u‖^2 = ‖v‖^2 + ‖u‖^2 - 2(u · v)`. Notice this holds for *every* triangle in the plane, even non-right triangles! It is the algebraic form of the law of cosines.
8. **`hypotenuse_eq_leg_diff`:** Applies `sub_sub_sub_cancel` to both coordinates to show that the hypotenuse vector `C - B` equals `(C - A) - (B - A)`, the difference of the two leg vectors anchored at vertex `A`.

### Step 3: Finishing the Pythagorean Theorem

9. **`pythagorean_vectors`:** Takes the general identity from `normSq_sub` and plugs in the right-angle hypothesis `hperp : Vec2.dot u v = 0`. The entire cross term `-(0 + 0)` collapses to `0`, leaving `normSq (v - u) = normSq u + normSq v`.
10. **`pythagorean_triangle`:** Unfolds `distSq`, rewrites the hypotenuse `C - B` as `(C - A) - (B - A)` via `hypotenuse_eq_leg_diff`, and hands the right-angle hypothesis `hright` directly to `pythagorean_vectors`. That completes the proof of `distSq B C = distSq A B + distSq A C`.
11. **Concrete 3-4-5 right triangle check (`example`):** Plugs in `A = (1, 2)`, `B = (4, 2)` (leg length 3), and `C = (1, 6)` (leg length 4), verifies `RightAngleAt A B C` by computation (`decide`), and applies `pythagorean_triangle` to confirm `distSq B C = 25`.

## 3. How Lean Works (A Beginner Guide)

### What Is a Proof Assistant?
A proof assistant is a programming language and typechecker designed to check mathematical arguments down to the last logical axiom. Unlike a computer algebra system (which computes numerical or symbolic answers) or a test suite (which checks a handful of inputs), a proof assistant verifies that a statement holds for *all* infinitely many valid inputs without a single unstated gap.

### Types and Propositions (Curry-Howard Correspondence)
In Lean, mathematical statements are **types**, and proofs are **programs (values) of those types**:
- A type like `Int` has values such as `3` or `-7`.
- A proposition like `distSq B C = distSq A B + distSq A C` is a type in `Prop`.
- Writing a valid theorem means constructing a term that inhabits that proposition's type. If no contradiction or missing step exists, the typechecker accepts the term; if even one case or hypothesis is missing, compilation fails with a type error.

### Tactics
Building raw proof terms by hand for long algebraic manipulations would be tedious, so Lean provides **tactics** inside `by ...` blocks:
- `unfold` replaces a definition with its body.
- `rw [lemma]` substitutes equals for equals inside the current goal.
- `calc` lays out a readable chain of equalities where each line gives its own justification.
- `exact` supplies a term that matches the remaining goal directly.
- `decide` asks Lean to evaluate a decidable finite check (like checking that a concrete dot product equals zero).

Tactics are just a convenient way to *construct* the underlying proof term. They do not bypass Lean's logic.

### The Trusted Kernel
After tactics finish generating a complete proof term, Lean hands that raw term to a small, independent program called the **kernel**. The kernel knows nothing about tactics, heuristics, or search; it only checks whether the final proof term strictly obeys the rules of Dependent Type Theory. Because the kernel is tiny and heavily audited, a proof that passes the kernel with no `sorry` and no extra axioms carries an extraordinarily high guarantee of correctness.

### What Is Mathlib?
**Mathlib** (`mathlib4`) is Lean 4's massive, community-maintained open-source mathematics library. It contains hundreds of thousands of formalized theorems across algebra, real and complex analysis, topology, number theory, probability, and Euclidean geometry (including `InnerProductGeometry` and `EuclideanSpace`). In a Mathlib-based project, you would typically import `Mathlib.Analysis.InnerProductSpace.PiL2` to work over `ℝ` directly; here we kept the proof self-contained so every single algebraic law is visible and `lake build` verifies in seconds with zero downloads.

## 4. Where Lean Is Used Beyond Textbook Geometry

- **Research mathematics formalization:** Mathematicians have used Lean and Mathlib to verify frontier research proofs, including Peter Scholze's Liquid Tensor Experiment, the Polynomial Freiman-Ruzsa (PFR) conjecture, and the ongoing community formalization of Fermat's Last Theorem.
- **Software and hardware verification:** Organizations use Lean to prove memory safety, compiler correctness, protocol state-machine invariants, and digital circuit properties (for example, AWS's Cedar authorization policy verification work and RISC-V / hardware formal models).
- **Cryptography and zero-knowledge systems:** Lean is increasingly used to formally specify elliptic curves, hash constructions, and zero-knowledge circuit constraints so subtle soundness bugs cannot slip into production protocols.
- **AI theorem proving:** Because Lean's kernel gives an objective, ungameable pass/fail verdict on every proof attempt, Lean 4 has become the primary benchmark and training environment for neuro-symbolic AI reasoning systems (such as AlphaProof, DeepSeek-Prover, and open community proof benchmarks).
- **University teaching:** Professors use Lean (including interactive courses like the Natural Number Game) to teach proof-writing to undergraduates, giving students instant, precise feedback on every logical step.

## License

[MIT](./LICENSE)
