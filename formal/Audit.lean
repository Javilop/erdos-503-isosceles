module

public import Transfer

/-! Public statements for axiom inspection and interface mutation tests. -/

public section
namespace Audit
open Isosceles

theorem internal (k : ℕ) :
    signAt k = (-1 : ℤ) ^ (k * (k + 1) / 2) :=
  Isosceles.internal_sign k

theorem odd_sum (s a : ℕ) :
    gauss (2 * s + 1) a = (2 : ℤ)^s * signAt (a + s) :=
  Isosceles.gauss_odd s a

theorem planes (l : ℕ) :
    (∑ y : Planes l, hyperbolic y) = (2 : ℤ) ^ l :=
  Isosceles.hyperbolic_sum l

theorem blocks (m l : ℕ) :
    (∑ u : Code m l, codeSign u) = gauss (m + 1) 0 * (2 : ℤ)^l :=
  Isosceles.code_sum m l

theorem cancel_outside {n : ℕ} (D : Singular n) (x : Cube n) (hx : x ∉ D.orth) :
    (∑ y ∈ D.words, ambient (plus x y)) = 0 :=
  D.outside_sum x hx

theorem reduce {n : ℕ} (D : Singular n) :
    gauss n 0 = ∑ x ∈ D.orth, ambient x :=
  D.reduce_sum

theorem fibre {n m l : ℕ} (R : Encoding n m l) (c : Code m l) :
    (R.D.orth.filter fun x => R.T x = c).card = R.D.words.card :=
  R.fibre_card c

theorem transfer {n m l : ℕ} (R : Encoding n m l) :
    gauss n 0 = (R.D.words.card : ℤ) * (gauss (m + 1) 0 * (2 : ℤ)^l) :=
  R.transfer

theorem opposite (s : ℕ) :
    signAt (4 * s^2 + 3 * s + 1) = -signAt s :=
  Isosceles.opposite_sign s

theorem obstruction (s l : ℕ) :
    ¬ Nonempty (Encoding (bound (4 * s + 1) + 2) (2 * s) l) :=
  Isosceles.obstruction s l

theorem ranks {s r t R : ℕ} (hs : 0 < s) (hr : r ≤ 4 * s + 1)
    (ht : t ≤ r) (htEven : t % 2 = 0) (hREven : R % 2 = 0)
    (lower : bound (4 * s + 1) + 2 ≤ R + 2 * (r + 1))
    (upper : R ≤ t.choose 2) :
    r = 4 * s + 1 ∧ t = 4 * s ∧ R = (4 * s).choose 2 :=
  Isosceles.rank_saturation hs hr ht htEven hREven lower upper

theorem relative_bound {d k N : ℕ} (lo : 25 ≤ d) (hi : d ≤ 45) (hk : 4 ≤ k)
    (hrel : relative d k N) : N < bound d :=
  Isosceles.large_ratio lo hi hk hrel

theorem small_ratio {k : ℕ} (h₂ : 2 ≤ k) (h₄ : k < 4) :
    (k - 1) * k % 4 = 2 :=
  Isosceles.small_ratio h₂ h₄

theorem excluded {s : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45) :
    ¬ ratioCases s :=
  Isosceles.no_ratio lo hi

theorem two_distance {s g : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45)
    (extract : bound (4 * s + 1) + 2 ≤ g → ratioCases s) :
    g ≤ bound (4 * s + 1) + 1 :=
  Isosceles.two_distance lo hi extract

theorem isosceles {s g M Mprev iso : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45)
    (extract : bound (4 * s + 1) + 2 ≤ g → ratioCases s)
    (spherical : M = bound (4 * s + 1)) (previous : Mprev = bound (4 * s))
    (yi : iso = max g (max (M + 1) (Mprev + 3))) :
    iso = bound (4 * s + 1) + 1 :=
  Isosceles.isosceles lo hi extract spherical previous yi

theorem values :
    bound 25 + 1 = 326 ∧ bound 29 + 1 = 436 ∧ bound 33 + 1 = 562 ∧
    bound 37 + 1 = 704 ∧ bound 41 + 1 = 862 ∧ bound 45 + 1 = 1036 :=
  Isosceles.six_values

end Audit

#print axioms Audit.internal
#print axioms Audit.odd_sum
#print axioms Audit.planes
#print axioms Audit.blocks
#print axioms Audit.cancel_outside
#print axioms Audit.reduce
#print axioms Audit.fibre
#print axioms Audit.transfer
#print axioms Audit.opposite
#print axioms Audit.obstruction
#print axioms Audit.ranks
#print axioms Audit.relative_bound
#print axioms Audit.small_ratio
#print axioms Audit.excluded
#print axioms Audit.two_distance
#print axioms Audit.isosceles
#print axioms Audit.values
