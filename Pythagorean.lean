/-
  Pythagorean Theorem in Lean 4 (zero external dependencies, zero sorry, zero new axioms).

  We formalize 2D Euclidean coordinate geometry over any commutative ring `R`
  (covering integers, rationals, and real numbers), prove the Pythagorean
  theorem step by step using explicit algebraic rewrites, and check a concrete
  3-4-5 right triangle in `Int`.
-/

namespace Euclidean2D

/-- Minimal commutative ring structure so the coordinate proof applies uniformly
    to integers, rational numbers, and real numbers without external packages. -/
class CommRing (R : Type u) extends Add R, Sub R, Mul R, Neg R, OfNat R 0 where
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  right_distrib : ∀ a b c : R, (a + b) * c = a * c + b * c
  neg_mul : ∀ a b : R, (-a) * b = -(a * b)
  mul_neg : ∀ a b : R, a * (-b) = -(a * b)
  neg_neg : ∀ a : R, -(-a) = a

/-- Standard `Int` instance of `CommRing`, proved directly from Lean 4 core lemmas. -/
instance : CommRing Int where
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  neg_mul := Int.neg_mul
  mul_neg := Int.mul_neg
  neg_neg := Int.neg_neg

/-- A point or vector `(x, y)` in the 2D Euclidean plane over `R`. -/
structure Vec2 (R : Type u) where
  x : R
  y : R
  deriving DecidableEq, Repr

variable {R : Type u} [CommRing R]

/-- Componentwise vector subtraction: displacement from `p` to `q`. -/
def Vec2.sub (q p : Vec2 R) : Vec2 R :=
  ⟨q.x - p.x, q.y - p.y⟩

/-- Componentwise vector addition. -/
def Vec2.add (u v : Vec2 R) : Vec2 R :=
  ⟨u.x + v.x, u.y + v.y⟩

/-- Dot product (inner product) of two 2D vectors. -/
def Vec2.dot (u v : Vec2 R) : R :=
  u.x * v.x + u.y * v.y

/-- Squared Euclidean length of a vector: `‖u‖² = u · u = u.x² + u.y²`. -/
def Vec2.normSq (u : Vec2 R) : R :=
  Vec2.dot u u

/-- Squared Euclidean distance between two points `p` and `q`. -/
def distSq (p q : Vec2 R) : R :=
  Vec2.normSq (Vec2.sub q p)

/-- Two vectors are perpendicular (orthogonal) when their dot product is zero. -/
def Perp (u v : Vec2 R) : Prop :=
  Vec2.dot u v = 0

/-- A triangle `A B C` has a right angle at vertex `A` when the two legs
    `AB = B - A` and `AC = C - A` are perpendicular. -/
def RightAngleAt (A B C : Vec2 R) : Prop :=
  Perp (Vec2.sub B A) (Vec2.sub C A)

/-! ### Step 1: Scalar algebra helpers proved explicitly -/

/-- Negation distributes over addition: `-(p + q) = (-p) + (-q)`. -/
theorem neg_add (p q : R) : -(p + q) = (-p) + (-q) := by
  have h : (p + q) + ((-p) + (-q)) = 0 := by
    calc (p + q) + ((-p) + (-q))
        = ((p + q) + (-p)) + (-q) := by rw [← CommRing.add_assoc]
      _ = (p + (q + (-p))) + (-q) := by rw [CommRing.add_assoc p q (-p)]
      _ = (p + ((-p) + q)) + (-q) := by rw [CommRing.add_comm q (-p)]
      _ = ((p + (-p)) + q) + (-q) := by rw [← CommRing.add_assoc p (-p) q]
      _ = (0 + q) + (-q) := by rw [CommRing.add_neg_cancel]
      _ = q + (-q) := by rw [CommRing.zero_add]
      _ = 0 := CommRing.add_neg_cancel q
  calc -(p + q)
      = -(p + q) + 0 := (CommRing.add_zero _).symm
    _ = -(p + q) + ((p + q) + ((-p) + (-q))) := by rw [h]
    _ = (-(p + q) + (p + q)) + ((-p) + (-q)) := by rw [← CommRing.add_assoc]
    _ = ((p + q) + -(p + q)) + ((-p) + (-q)) := by rw [CommRing.add_comm (-(p + q)) (p + q)]
    _ = 0 + ((-p) + (-q)) := by rw [CommRing.add_neg_cancel]
    _ = (-p) + (-q) := CommRing.zero_add _

/-- Four-term regrouping law: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem rearrange4 (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d)
      = a + (b + (c + d)) := CommRing.add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [← CommRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [CommRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [CommRing.add_assoc c b d]
    _ = (a + c) + (b + d) := (CommRing.add_assoc a c (b + d)).symm

/-- Negation of zero is zero: `-0 = 0`. -/
theorem neg_zero : -(0 : R) = 0 := by
  calc -(0 : R) = 0 + -(0 : R) := (CommRing.zero_add _).symm
    _ = 0 := CommRing.add_neg_cancel 0

/-- `(a - b) * (a - b) = (a * a + b * b) + -(a * b + a * b)`. -/
theorem sq_sub_expand (a b : R) :
    (a - b) * (a - b) = (a * a + b * b) + -(a * b + a * b) := by
  rw [CommRing.sub_eq_add_neg]
  rw [CommRing.right_distrib]
  rw [CommRing.left_distrib, CommRing.left_distrib]
  rw [CommRing.mul_neg, CommRing.neg_mul, CommRing.neg_mul, CommRing.mul_neg, CommRing.neg_neg]
  rw [CommRing.mul_comm b a]
  rw [neg_add]
  calc (a * a + -(a * b)) + (-(a * b) + b * b)
      = (a * a + -(a * b)) + (b * b + -(a * b)) := by rw [CommRing.add_comm (-(a * b)) (b * b)]
    _ = (a * a + b * b) + (-(a * b) + -(a * b)) := rearrange4 (a * a) (-(a * b)) (b * b) (-(a * b))

/-- Translation invariance of differences: `(c - a) - (b - a) = c - b`. -/
theorem sub_sub_sub_cancel (a b c : R) :
    (c - a) - (b - a) = c - b := by
  rw [CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg, CommRing.sub_eq_add_neg]
  rw [neg_add, CommRing.neg_neg]
  calc (c + -a) + (-b + a)
      = ((c + -a) + a) + -b := by rw [CommRing.add_comm (-b) a, ← CommRing.add_assoc]
    _ = (c + (-a + a)) + -b := by rw [CommRing.add_assoc c (-a) a]
    _ = (c + (a + -a)) + -b := by rw [CommRing.add_comm (-a) a]
    _ = (c + 0) + -b := by rw [CommRing.add_neg_cancel]
    _ = c + -b := by rw [CommRing.add_zero]

/-! ### Step 2: Coordinate law of cosines -/

/-- Exact vector expansion:
    `‖v - u‖² = ‖v‖² + ‖u‖² + -(u · v + u · v)`. -/
theorem normSq_sub (u v : Vec2 R) :
    Vec2.normSq (Vec2.sub v u) =
      (Vec2.normSq v + Vec2.normSq u) + -(Vec2.dot u v + Vec2.dot u v) := by
  unfold Vec2.normSq Vec2.dot Vec2.sub
  dsimp only
  rw [sq_sub_expand v.x u.x, sq_sub_expand v.y u.y]
  rw [rearrange4]
  rw [rearrange4 (v.x * v.x) (u.x * u.x) (v.y * v.y) (u.y * u.y)]
  rw [← neg_add]
  rw [CommRing.mul_comm v.x u.x, CommRing.mul_comm v.y u.y]
  rw [rearrange4 (u.x * v.x) (u.x * v.x) (u.y * v.y) (u.y * v.y)]

/-- The hypotenuse displacement `C - B` equals the leg difference `(C - A) - (B - A)`. -/
theorem hypotenuse_eq_leg_diff (A B C : Vec2 R) :
    Vec2.sub C B = Vec2.sub (Vec2.sub C A) (Vec2.sub B A) := by
  unfold Vec2.sub
  dsimp only
  congr 1
  · exact (sub_sub_sub_cancel A.x B.x C.x).symm
  · exact (sub_sub_sub_cancel A.y B.y C.y).symm

/-! ### Step 3: Main Theorems -/

/-- **Pythagorean Theorem (Vector Form):**
    If vectors `u` and `v` are perpendicular (`u · v = 0`), then
    `‖v - u‖² = ‖u‖² + ‖v‖²`. -/
theorem pythagorean_vectors (u v : Vec2 R) (hperp : Perp u v) :
    Vec2.normSq (Vec2.sub v u) = Vec2.normSq u + Vec2.normSq v := by
  rw [normSq_sub u v]
  unfold Perp at hperp
  rw [hperp, CommRing.add_zero, neg_zero, CommRing.add_zero]
  rw [CommRing.add_comm]

/-- **Pythagorean Theorem (Triangle Form):**
    For any triangle `A B C` in the 2D Euclidean plane with a right angle at `A`,
    the square of the hypotenuse `BC` equals the sum of the squares of the two legs `AB` and `AC`. -/
theorem pythagorean_triangle (A B C : Vec2 R) (hright : RightAngleAt A B C) :
    distSq B C = distSq A B + distSq A C := by
  unfold distSq
  rw [hypotenuse_eq_leg_diff A B C]
  exact pythagorean_vectors (Vec2.sub B A) (Vec2.sub C A) hright

/-- **Concrete verification example (the classic 3-4-5 right triangle):**
    With `A = (1, 2)`, `B = (4, 2)` (leg length 3), and `C = (1, 6)` (leg length 4),
    the triangle has a right angle at `A` and hypotenuse squared `3² + 4² = 25 = 5²`. -/
example :
    let A : Vec2 Int := ⟨1, 2⟩
    let B : Vec2 Int := ⟨4, 2⟩
    let C : Vec2 Int := ⟨1, 6⟩
    RightAngleAt A B C ∧ distSq B C = 25 := by
  have hright : RightAngleAt (⟨1, 2⟩ : Vec2 Int) ⟨4, 2⟩ ⟨1, 6⟩ := by
    unfold RightAngleAt Perp Vec2.dot Vec2.sub
    decide
  refine ⟨hright, ?_⟩
  have h := pythagorean_triangle (⟨1, 2⟩ : Vec2 Int) ⟨4, 2⟩ ⟨1, 6⟩ hright
  have hlegs : distSq (⟨1, 2⟩ : Vec2 Int) ⟨4, 2⟩ + distSq (⟨1, 2⟩ : Vec2 Int) ⟨1, 6⟩ = 25 := by
    unfold distSq Vec2.normSq Vec2.dot Vec2.sub
    decide
  exact h.trans hlegs

end Euclidean2D

-- Verify during build that both theorems rely on zero axioms (no sorryAx, no custom axioms).
#print axioms Euclidean2D.pythagorean_vectors
#print axioms Euclidean2D.pythagorean_triangle
