module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S05

section

variable {x y : ℝ}

example (h : y > x ^ 2) : y > 0 ∨ y < -1 := by
  left
  linarith [pow_two_nonneg x]

example (h : -y > x ^ 2 + 1) : y > 0 ∨ y < -1 := by
  right
  linarith [pow_two_nonneg x]

example (h : y > 0) : y > 0 ∨ y < -1 :=
  Or.inl h

example (h : y < -1) : y > 0 ∨ y < -1 :=
  Or.inr h

example : x < |y| → x < y ∨ x < -y := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h]
    intro h; left; exact h
  · rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  case inl h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  case inr h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  cases le_or_gt 0 y
  next h =>
    rw [abs_of_nonneg h]
    intro h; left; exact h
  next h =>
    rw [abs_of_neg h]
    intro h; right; exact h

example : x < |y| → x < y ∨ x < -y := by
  match le_or_gt 0 y with
    | Or.inl h =>
      rw [abs_of_nonneg h]
      intro h; left; exact h
    | Or.inr h =>
      rw [abs_of_neg h]
      intro h; right; exact h

namespace MyAbs

theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    linarith

theorem neg_le_abs (x : ℝ) : -x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg h]

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rcases le_or_gt 0 (x + y) with h | h
  · rw [abs_of_nonneg h]
    linarith [MyAbs.le_abs_self x, MyAbs.le_abs_self y]
  · rw [abs_of_neg h]
    linarith [MyAbs.neg_le_abs x, MyAbs.neg_le_abs y]

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  constructor
  · intro hxay
    rcases le_or_gt 0 y with h | h
    · left; rw [abs_of_nonneg h] at hxay; exact hxay
    · right; rw [abs_of_neg h] at hxay; exact hxay
  · intro h
    rcases h with hxy | hxmy
    · exact lt_of_lt_of_le hxy (le_abs_self y)
    · exact lt_of_lt_of_le hxmy (neg_le_abs y)

theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  constructor
  · intro haxlty
    rcases le_or_gt 0 x with hx | hnx
    · constructor
      · rw [abs_of_nonneg hx] at haxlty; linarith
      · rw [abs_of_nonneg hx] at haxlty; exact haxlty
    · constructor
      · rw [abs_of_neg hnx] at haxlty; linarith
      · rw [abs_of_neg hnx] at haxlty; linarith
  · intro hc
    rcases hc with ⟨hneg, hpos⟩
    rcases le_or_gt 0 x with hx | hnx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_neg hnx]; linarith

end MyAbs

end

example {x : ℝ} (h : x ≠ 0) : x < 0 ∨ x > 0 := by
  rcases lt_trichotomy x 0 with xlt | xeq | xgt
  · left
    exact xlt
  · contradiction
  · right; exact xgt

example {m n k : ℕ} (h : m ∣ n ∨ m ∣ k) : m ∣ n * k := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [mul_assoc]
    apply dvd_mul_right
  · rw [mul_comm, mul_assoc]
    apply dvd_mul_right

example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x, y, h | h⟩ <;> linarith [sq_nonneg x, sq_nonneg y]

example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  -- simp at h
  -- exact h
  have hmul : (x - 1) * (x + 1) = 0 := by
    linarith
  have hor : x - 1 = 0 ∨ x + 1 = 0 := by
    exact eq_zero_or_eq_zero_of_mul_eq_zero hmul
  rcases hor with hm1 | hp1
  · have h1 : x = 1 := by
      linarith
    exact Or.inl h1
  · have h2 : x = -1 := by
      linarith
    exact Or.inr h2

example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have hmul : (x - y) * (x + y) = 0 := by
    linarith
  have hor : x - y = 0 ∨ x + y = 0 := by
    exact eq_zero_or_eq_zero_of_mul_eq_zero hmul
  rcases hor with hxy | hxmy
  · have h1 : x = y := by
      linarith
    exact Or.inl h1
  · have h2 : x = -y := by
      linarith
    exact Or.inr h2

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have hsq : x ^ 2 - 1 = 0 := by
    rw [h]
    ring
  have hmul : (x - 1) * (x + 1) = 0 := by
    rw [←hsq]
    ring
  have hor : x - 1 = 0 ∨ x + 1 = 0 := by
    exact eq_zero_or_eq_zero_of_mul_eq_zero hmul
  rcases hor with hm1 | hp1
  · have h1 : x = 1 := by
      exact eq_of_sub_eq_zero hm1
    exact Or.inl h1
  · have h2 : x = -1 := by
      exact eq_neg_iff_add_eq_zero.mpr hp1
    exact Or.inr h2

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have hsq : x ^ 2 - y ^ 2 = 0 := by
    rw [h]
    ring
  have hmul : (x - y) * (x + y) = 0 := by
    rw [←hsq]
    ring
  have hor : x - y = 0 ∨ x + y = 0 := by
    exact eq_zero_or_eq_zero_of_mul_eq_zero hmul
  rcases hor with hxy | hxmy
  · have h1 : x = y := by
      exact eq_of_sub_eq_zero hxy
    exact Or.inl h1
  · have h2 : x = -y := by
      exact eq_neg_iff_add_eq_zero.mpr hxmy
    exact Or.inr h2

end

example (P : Prop) : ¬¬P → P := by
  intro h
  cases em P
  · assumption
  · contradiction

example (P : Prop) : ¬¬P → P := by
  intro h
  by_cases h' : P
  · assumption
  contradiction

example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor
  · intro hpq
    by_cases hp : P
    · exact Or.inr (hpq hp)
    · exact Or.inl hp
  · intro hnpq hp
    rcases hnpq with hnp | hq
    · exact absurd hp hnp
    · exact hq
