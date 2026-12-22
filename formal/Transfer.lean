module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Binary Gauss sums for two-distance sets

The input to the obstruction is a finite binary encoding of the second-moment
map. No Euclidean configuration, lattice or choice of symplectic basis is
postulated by this file. The paper derives the input from those data.

All sums here are integers. The contribution of a word of odd weight is zero,
so summing over the cube implements the restriction to the even-weight space.
-/

@[expose] public section

namespace Isosceles
open Finset

abbrev Cube (n : ℕ) := Fin n → Bool

def weight {n : ℕ} (x : Cube n) : ℕ :=
  ∑ i, (x i).toNat

/-- The real part of i to the power k. -/
def quarter (k : ℕ) : ℤ :=
  if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

def ambient {n : ℕ} (x : Cube n) : ℤ := quarter (weight x)

def gauss (n a : ℕ) : ℤ := ∑ x : Cube n, quarter (weight x + a)

def signAt (a : ℕ) : ℤ := quarter a + quarter (a + 1)

theorem quarter_shift (a : ℕ) : quarter (a + 2) = -quarter a := by
  unfold quarter
  split_ifs <;> omega

theorem sign_rule (a : ℕ) :
    signAt a = if a % 4 = 0 ∨ a % 4 = 3 then 1 else -1 := by
  unfold signAt quarter
  split_ifs <;> omega

theorem sign_unit (a : ℕ) : signAt a = 1 ∨ signAt a = -1 := by
  rw [sign_rule]
  split <;> simp

/-- For k internal pair coordinates equal to one, the exponent is
k + choose k 2, i.e. k(k+1)/2. -/
theorem internal_sign (k : ℕ) :
    signAt k = (-1 : ℤ) ^ (k * (k + 1) / 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
    rw [step, pow_add, ← ih]
    have h : (-1 : ℤ) ^ (k + 1) = (-1 : ℤ) ^ ((k + 1) % 2) := by
      conv_lhs => rw [← Nat.div_add_mod (k + 1) 2, pow_add, pow_mul]
      simp
    rw [h]
    have hp : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
    rcases hp with hp | hp <;> rw [hp] <;> simp only [pow_zero, pow_one, mul_one, mul_neg]
    all_goals rw [sign_rule, sign_rule]
    all_goals split_ifs <;> omega

private theorem weight_cons {n : ℕ} (b : Bool) (x : Cube n) :
    weight (Fin.cons b x : Cube (n + 1)) = b.toNat + weight x := by
  simp [weight, Fin.sum_univ_succ]

theorem gauss_next (n a : ℕ) :
    gauss (n + 1) a = gauss n (a + 1) + gauss n a := by
  unfold gauss
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) fun _ => Bool),
    Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ x : Cube n, quarter (weight (Fin.cons true x : Cube (n + 1)) + a)) +
    (∑ x : Cube n, quarter (weight (Fin.cons false x : Cube (n + 1)) + a)) = _
  simp [weight_cons, add_comm, add_left_comm]

theorem gauss_shift (n a : ℕ) :
    gauss n (a + 2) = -gauss n a := by
  unfold gauss
  simp_rw [← add_assoc, quarter_shift]
  rw [Finset.sum_neg_distrib]

theorem gauss_pair (n a : ℕ) :
    gauss (n + 2) a = 2 * gauss n (a + 1) := by
  rw [gauss_next, gauss_next, gauss_next, gauss_shift]
  ring

theorem gauss_odd (s a : ℕ) :
    gauss (2 * s + 1) a = (2 : ℤ)^s * signAt (a + s) := by
  induction s generalizing a with
  | zero =>
    rw [Nat.mul_zero, zero_add, gauss_next]
    simp [gauss, weight, signAt, add_comm]
  | succ s ih =>
    rw [show 2 * (s + 1) + 1 = 2 * s + 1 + 2 by omega, gauss_pair, ih,
      show a + 1 + s = a + (s + 1) by omega, pow_succ]
    ring

abbrev Planes (l : ℕ) := Fin l → Bool × Bool

def planeSign (b : Bool × Bool) : ℤ := if b.1 && b.2 then -1 else 1

def hyperbolic {l : ℕ} (y : Planes l) : ℤ := ∏ i, planeSign (y i)

theorem plane_sum : (∑ b : Bool × Bool, planeSign b) = 2 := by
  rw [Fintype.sum_prod_type]
  simp [planeSign]

theorem hyperbolic_sum (l : ℕ) :
    (∑ y : Planes l, hyperbolic y) = (2 : ℤ) ^ l := by
  induction l with
  | zero => simp [hyperbolic]
  | succ l ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := l) fun _ => Bool × Bool),
      Fintype.sum_prod_type]
    change (∑ b : Bool × Bool, ∑ y : Planes l,
      hyperbolic (Fin.cons b y : Planes (l + 1))) = _
    have h (b : Bool × Bool) (y : Planes l) :
        hyperbolic (Fin.cons b y : Planes (l + 1)) = planeSign b * hyperbolic y := by
      simp [hyperbolic, Fin.prod_univ_succ]
    simp_rw [h, ← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, plane_sum, pow_succ']

/-- m within-pair coordinates and l independent hyperbolic planes. -/
abbrev Code (m l : ℕ) := Cube m × Planes l

def codeSign {m l : ℕ} (u : Code m l) : ℤ :=
  signAt (weight u.1) * hyperbolic u.2

theorem code_sum (m l : ℕ) :
    (∑ u : Code m l, codeSign u) = gauss (m + 1) 0 * (2 : ℤ)^l := by
  rw [Fintype.sum_prod_type, gauss_next]
  simp only [codeSign, ← Finset.mul_sum, hyperbolic_sum]
  rw [← Finset.sum_mul]
  simp [gauss, signAt, Finset.sum_add_distrib, add_comm]

/-! ## Orthogonal reduction by a totally singular binary code -/

def plus {n : ℕ} (x y : Cube n) : Cube n := fun i => x i ^^ y i

def dotCount {n : ℕ} (x y : Cube n) : ℕ :=
  ∑ i, (x i && y i).toNat

theorem plus_cancel {n : ℕ} (x y : Cube n) : plus (plus x y) y = x := by
  funext i
  simp [plus]

theorem weight_plus {n : ℕ} (x y : Cube n) :
    weight (plus x y) + 2 * dotCount x y = weight x + weight y := by
  unfold weight dotCount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold plus
  cases x i <;> cases y i <;> rfl

theorem dot_plus {n : ℕ} (x y z : Cube n) :
    dotCount (plus x y) z % 2 = (dotCount x z + dotCount y z) % 2 := by
  have h : dotCount (plus x y) z + 2 * (∑ i, (x i && y i && z i).toNat) =
      dotCount x z + dotCount y z := by
    unfold dotCount
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold plus
    cases x i <;> cases y i <;> cases z i <;> rfl
  omega

theorem dot_comm {n : ℕ} (x y : Cube n) : dotCount x y = dotCount y x := by
  simp only [dotCount, Bool.and_comm]

theorem ambient_translate {n : ℕ} (x y : Cube n) (hy : weight y % 4 = 0) :
    ambient (plus x y) =
      if dotCount x y % 2 = 0 then ambient x else -ambient x := by
  have h := weight_plus x y
  unfold ambient quarter
  split_ifs <;> omega

/-- A nonempty subspace of the binary cube all of whose weights are divisible by four. -/
structure Singular (n : ℕ) where
  words : Finset (Cube n)
  inhabited : words.Nonempty
  closed : ∀ x ∈ words, ∀ y ∈ words, plus x y ∈ words
  zero : ∀ x ∈ words, weight x % 4 = 0

namespace Singular

variable {n : ℕ} (D : Singular n)

/-- Orthogonal complement inside the even-weight subspace. -/
def orth : Finset (Cube n) :=
  Finset.univ.filter fun x => weight x % 2 = 0 ∧ ∀ y ∈ D.words, dotCount x y % 2 = 0

theorem mem_orth (x : Cube n) :
    x ∈ D.orth ↔ weight x % 2 = 0 ∧ ∀ y ∈ D.words, dotCount x y % 2 = 0 := by
  simp only [orth, Finset.mem_filter, Finset.mem_univ, true_and]

theorem inside {x : Cube n} (hx : x ∈ D.words) : x ∈ D.orth := by
  rw [mem_orth]
  have h₁ := D.zero x hx
  refine ⟨by omega, ?_⟩
  intro y hy
  have h₂ := D.zero y hy
  have h₃ := D.zero _ (D.closed x hx y hy)
  have h₄ := weight_plus x y
  omega

theorem orth_closed {x y : Cube n} (hx : x ∈ D.orth) (hy : y ∈ D.orth) :
    plus x y ∈ D.orth := by
  rw [mem_orth] at hx hy ⊢
  have h := weight_plus x y
  refine ⟨by omega, ?_⟩
  intro z hz
  rw [dot_plus, Nat.add_mod, hx.2 z hz, hy.2 z hz]

theorem outside_sum (x : Cube n) (hx : x ∉ D.orth) :
    (∑ y ∈ D.words, ambient (plus x y)) = 0 := by
  by_cases hw : weight x % 2 = 0
  · have exists_odd : ∃ z ∈ D.words, dotCount x z % 2 ≠ 0 := by
      by_contra! h
      exact hx ((D.mem_orth x).mpr ⟨hw, h⟩)
    obtain ⟨z, hz, odd⟩ := exists_odd
    have rev : (∑ y ∈ D.words, ambient (plus x y)) =
        ∑ y ∈ D.words, -ambient (plus x y) := by
      apply Finset.sum_bij' (fun y _ => plus y z) (fun y _ => plus y z)
      · exact fun y hy => D.closed y hy z hz
      · exact fun y hy => D.closed y hy z hz
      · exact fun y _ => plus_cancel y z
      · exact fun y _ => plus_cancel y z
      · intro y hy
        rw [ambient_translate _ _ (D.zero y hy),
          ambient_translate _ _ (D.zero _ (D.closed y hy z hz)),
          dot_comm x (plus y z), dot_plus, dot_comm y x, dot_comm z x]
        split_ifs <;> omega
    rw [Finset.sum_neg_distrib] at rev
    omega
  · have hzero : ambient x = 0 := by unfold ambient quarter; split_ifs <;> omega
    apply Finset.sum_eq_zero
    intro y hy
    rw [ambient_translate _ _ (D.zero y hy), hzero]
    simp

theorem translate_sum (y : Cube n) :
    (∑ x : Cube n, ambient (plus x y)) = gauss n 0 := by
  let e : Cube n ≃ Cube n :=
    ⟨fun x => plus x y, fun x => plus x y, fun x => plus_cancel x y, fun x => plus_cancel x y⟩
  exact e.sum_comp ambient

theorem reduce_sum : gauss n 0 = ∑ x ∈ D.orth, ambient x := by
  have hp : (D.words.card : ℤ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr D.inhabited)).ne'
  apply mul_left_cancel₀ hp
  calc
    (D.words.card : ℤ) * gauss n 0 =
        ∑ y ∈ D.words, ∑ x : Cube n, ambient (plus x y) := by
          simp [translate_sum]
    _ = ∑ x : Cube n, ∑ y ∈ D.words, ambient (plus x y) := Finset.sum_comm
    _ = ∑ x ∈ D.orth, ∑ y ∈ D.words, ambient (plus x y) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          exact fun x _ hx => D.outside_sum x hx
    _ = (D.words.card : ℤ) * ∑ x ∈ D.orth, ambient x := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          have h : ∀ y ∈ D.words, ambient (plus x y) = ambient x := by
            intro y hy
            rw [ambient_translate _ _ (D.zero y hy), ite_eq_left (((D.mem_orth x).mp hx).2 y hy)]
          rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

end Singular

/-- The properties used from the binary second-moment map T. Its values
outside the orthogonal complement play no role. Regularity of its fibres
is proved below from the coset criterion, not assumed as a count. -/
structure Encoding (n m l : ℕ) where
  D : Singular n
  T : Cube n → Code m l
  sound : ∀ x ∈ D.orth, ambient x = codeSign (T x)
  onto : ∀ c, ∃ x ∈ D.orth, T x = c
  cosets : ∀ x ∈ D.orth, ∀ y ∈ D.orth, T x = T y ↔ plus x y ∈ D.words

namespace Encoding
variable {n m l : ℕ} (R : Encoding n m l)

theorem fibre_card (c : Code m l) :
    (R.D.orth.filter fun x => R.T x = c).card = R.D.words.card := by
  obtain ⟨y, hy, rfl⟩ := R.onto c
  apply Finset.card_bij' (fun x _ => plus x y) (fun d _ => plus d y)
  · intro x hx
    obtain ⟨h, e⟩ := Finset.mem_filter.mp hx
    exact (R.cosets x h y hy).mp e
  · intro d hd
    have h := R.D.orth_closed (R.D.inside hd) hy
    refine Finset.mem_filter.mpr ⟨h, (R.cosets _ h y hy).mpr ?_⟩
    rwa [plus_cancel]
  · exact fun x _ => plus_cancel x y
  · exact fun d _ => plus_cancel d y

theorem transfer :
    gauss n 0 = (R.D.words.card : ℤ) * (gauss (m + 1) 0 * (2 : ℤ)^l) := by
  rw [R.D.reduce_sum, ← code_sum, ← Finset.sum_fiberwise R.D.orth R.T ambient,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have h : ∀ x ∈ R.D.orth.filter (fun x => R.T x = c),
      ambient x = codeSign c := by
    intro x hx
    obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hx
    rw [R.sound x hw, hc]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, R.fibre_card]

end Encoding

/-- B(d) is the simplex-edge count. -/
def bound (d : ℕ) : ℕ := (d + 1).choose 2

theorem bound_odd (s : ℕ) :
    bound (4 * s + 1) + 2 = 2 * (4 * s^2 + 3 * s + 1) + 1 := by
  unfold bound
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  have h : (4 * s + 1 + 1) * (4 * s + 1) = 16 * s^2 + 12 * s + 2 := by ring
  rw [h]
  omega

theorem opposite_sign (s : ℕ) :
    signAt (4 * s^2 + 3 * s + 1) = -signAt s := by
  have h : (4 * s^2 + 3 * s + 1) % 4 = (3 * (s % 4) + 1) % 4 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [sign_rule, sign_rule, h]
  have cases : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases cases with c | c | c | c <;> rw [c] <;> decide

/-- Even allowing any number l of additional hyperbolic planes and any
positive multiplicity, the two integer Gauss sums have opposite signs. -/
theorem incompatible (s l r : ℕ) (hr : 0 < r) :
    gauss (bound (4 * s + 1) + 2) 0 ≠
      (r : ℤ) * (gauss (2 * s + 1) 0 * (2 : ℤ)^l) := by
  rw [bound_odd, gauss_odd, gauss_odd, zero_add, zero_add, opposite_sign]
  have h₁ : (0 : ℤ) < 2 ^ (4 * s^2 + 3 * s + 1) := by positivity
  have h₂ : (0 : ℤ) < (r : ℤ) * (2 ^ s * 2 ^ l) := by positivity
  rcases sign_unit s with e | e <;> rw [e] <;> ring_nf at * <;> omega

theorem obstruction (s l : ℕ) :
    ¬ Nonempty (Encoding (bound (4 * s + 1) + 2) (2 * s) l) := by
  rintro ⟨R⟩
  exact incompatible s l _ (Finset.card_pos.mpr R.D.inhabited) R.transfer

/-! ## The rank and dimension arithmetic -/

/-- The numerical consequences of the rank inequalities. The input R is
the polar rank on the binary affine-relation space. -/
theorem rank_saturation {s r t R : ℕ} (hs : 0 < s) (hr : r ≤ 4 * s + 1)
    (ht : t ≤ r) (htEven : t % 2 = 0) (hREven : R % 2 = 0)
    (lower : bound (4 * s + 1) + 2 ≤ R + 2 * (r + 1))
    (upper : R ≤ t.choose 2) :
    r = 4 * s + 1 ∧ t = 4 * s ∧ R = (4 * s).choose 2 := by
  have b : bound (4 * s + 1) = 4 * s + 1 + (4 * s + (4 * s).choose 2) := by
    unfold bound
    rw [Nat.choose_succ_succ, Nat.choose_succ_succ (4 * s) 1,
      Nat.choose_one_right, Nat.choose_one_right]
  have h : (4 * s).choose 2 = 2 * (s * (4 * s - 1)) := by
    rw [Nat.choose_two_right,
        show 4 * s * (4 * s - 1) = 4 * (s * (4 * s - 1)) by ring]
    omega
  have ht' : t ≤ 4 * s := by omega
  have hle := Nat.choose_le_choose 2 ht'
  have heq : R = (4 * s).choose 2 := by omega
  refine ⟨by omega, ?_, heq⟩
  by_contra hn
  have hstep := Nat.choose_le_choose 2 (show t + 1 ≤ 4 * s by omega)
  rw [Nat.choose_succ_succ, Nat.choose_one_right] at hstep
  change t + t.choose 2 ≤ (4 * s).choose 2 at hstep
  have hpos := Nat.choose_le_choose 2 (show 2 ≤ 4 * s by omega)
  rw [Nat.choose_self] at hpos
  have htpos : t ≠ 0 := by
    intro hz
    subst t
    have hu : R ≤ 0 := upper
    omega
  omega

theorem bound_double (d : ℕ) : 2 * bound d = (d + 1) * d := by
  unfold bound
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  apply Nat.two_mul_div_two_of_even
  by_cases h : d % 2 = 0
  · exact Even.mul_left (Nat.even_iff.mpr h) _
  · exact Even.mul_right (Nat.even_iff.mpr (by omega)) _

/-- Bu et al.'s relative bound, used here as an integer inequality with
a positive denominator. -/
def relative (d k N : ℕ) : Prop :=
  N * (4 * k * (k - 1) - d) ≤ 4 * k * (k - 1) * (d + 1)

theorem large_ratio {d k N : ℕ} (lo : 25 ≤ d) (hi : d ≤ 45) (hk : 4 ≤ k)
    (hrel : relative d k N) : N < bound d := by
  let A := 4 * k * (k - 1)
  have hA : 48 ≤ A := Nat.mul_le_mul
    (show 16 ≤ 4 * k by omega) (show 3 ≤ k - 1 by omega)
  have hq : d * d + 96 < 48 * d := by
    have hs : (45 - d + d) * d = 45 * d := by rw [Nat.sub_add_cancel hi]
    have hl := Nat.mul_le_mul_right (45 - d) (show 3 ≤ d by omega)
    nlinarith
  have hgap : 2 * A < d * (A - d) := by
    have h₁ : (A - 48 + 48) * d = A * d := by rw [Nat.sub_add_cancel hA]
    have h₂ : (A - d + d) * d = A * d := by rw [Nat.sub_add_cancel (by omega : d ≤ A)]
    have h₃ := Nat.mul_le_mul_right (A - 48) (show 2 ≤ d by omega)
    have h₄ := Nat.sub_add_cancel hA
    nlinarith
  by_contra! hN
  have h : bound d * (A - d) ≤ A * (d + 1) :=
    (Nat.mul_le_mul_right _ hN).trans hrel
  have h' := Nat.mul_le_mul_left 2 h
  rw [← mul_assoc, bound_double] at h'
  have h'' := Nat.mul_lt_mul_of_pos_left hgap (Nat.succ_pos d)
  nlinarith

theorem small_ratio {k : ℕ} (h₂ : 2 ≤ k) (h₄ : k < 4) :
    (k - 1) * k % 4 = 2 := by
  have hk : k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl <;> decide

/-- The arithmetic interface to the geometric argument. A subset of
size B + 2 supplies an integer ratio k. For large k it supplies the
relative bound, and for (k-1)k congruent to two it supplies the finite
second-moment encoding in symplectic coordinates. The model fixes the
number of hyperbolic planes to twice the number of unordered pairs of
symplectic blocks. -/
def ratioCases (s : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧
    (4 ≤ k → relative (4 * s + 1) k (bound (4 * s + 1) + 2)) ∧
    ((k - 1) * k % 4 = 2 →
      Nonempty (Encoding (bound (4 * s + 1) + 2) (2 * s) (2 * (2 * s).choose 2)))

theorem no_ratio {s : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45) :
    ¬ ratioCases s := by
  rintro ⟨k, hk, hlarge, hsmall⟩
  by_cases h : 4 ≤ k
  · have := large_ratio lo hi h (hlarge h)
    omega
  · exact obstruction s _ (hsmall (small_ratio hk (by omega)))

/-- The conditional bound on the two-distance maximum g. -/
theorem two_distance {s g : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45)
    (extract : bound (4 * s + 1) + 2 ≤ g → ratioCases s) :
    g ≤ bound (4 * s + 1) + 1 := by
  by_contra! h
  exact no_ratio lo hi (extract h)

/-- Deduction from the geometric input and Yi's maximum formula. -/
theorem isosceles {s g M Mprev iso : ℕ} (lo : 25 ≤ 4 * s + 1) (hi : 4 * s + 1 ≤ 45)
    (extract : bound (4 * s + 1) + 2 ≤ g → ratioCases s)
    (spherical : M = bound (4 * s + 1)) (previous : Mprev = bound (4 * s))
    (yi : iso = max g (max (M + 1) (Mprev + 3))) :
    iso = bound (4 * s + 1) + 1 := by
  have hg := two_distance lo hi extract
  have step : bound (4 * s + 1) = 4 * s + 1 + bound (4 * s) := by
    unfold bound
    rw [Nat.choose_succ_succ (4 * s + 1) 1, Nat.choose_one_right]
  omega

theorem six_values :
    bound 25 + 1 = 326 ∧ bound 29 + 1 = 436 ∧ bound 33 + 1 = 562 ∧
    bound 37 + 1 = 704 ∧ bound 41 + 1 = 862 ∧ bound 45 + 1 = 1036 := by
  simp only [bound, Nat.choose_two_right]
  decide

end Isosceles
