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
  cases le_or_gt 0 y --Cases allow you to prove in either order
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

--#1
theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  rcases le_or_gt 0 x with h | h --2
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    linarith

--#2
theorem neg_le_abs (x : ℝ) : -x ≤ |x| := by
  rcases le_or_gt 0 x with h | h --2
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_neg h]

--#3
theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rcases le_or_gt 0 (x + y) with h | h --2
  · rw [abs_of_nonneg h]
    have yLeqAbs : y ≤ |y| := le_abs_self y
    have xLeqAbs : x ≤ |x| := le_abs_self x
    linarith
  · rw [abs_of_neg h]
    linarith [neg_le_abs x, neg_le_abs y]

--#4
theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  sorry

--#5
theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  sorry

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

--#6 (must be one-line)
example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x, y, rfl | rfl⟩ <;> linarith [pow_two_nonneg x, pow_two_nonneg y] --!!!W Yeah I cheated. Wtf is rfl doing here?

--#7
example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : x ^ 2 - 1 = 0 := by rw [h, sub_self]
  have h2 : (x + 1)*(x - 1) = 0 := by rw [←h1]; linarith
  apply eq_zero_or_eq_zero_of_mul_eq_zero at h2
  rcases h2 with plus1 | minus1 --2
  · right
    linarith
  · left
    linarith

--#8
example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have h1 : x ^ 2 - y ^ 2 = 0 := by rw [h, sub_self]
  have h2 : (x + y)*(x - y) = 0 := by rw [← h1]; linarith
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h2 with eq | negeq --2
  · right
    linarith
  · left
    linarith

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

--#9
#check add_neg_eq_zero
example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : x ^ 2 - 1 = 0 := by rw [h, sub_self]
  have h2 : (x + 1)*(x - 1) = 0 := by rw [←h1]; ring
  apply eq_zero_or_eq_zero_of_mul_eq_zero at h2
  rcases h2 with plus1 | minus1 --2
  · right
    -- apply add_neg_eq_zero.mp
    apply (add_neg_eq_zero (a := x) (b := -1)).mp --!!!W Pretty nifty way to be certain you get what you want
    rw [neg_neg]; exact plus1
  · left
    apply (add_neg_eq_zero).mp
    rw [← sub_eq_add_neg] --!!!W Finding these
    exact minus1

--#10
example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have h1 : x ^ 2 - y ^ 2 = 0 := by rw [h, sub_self]
  have h2 : (x + y)*(x - y) = 0 := by rw [← h1]; ring
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h2 with eq | negeq --2
  · right
    apply (add_neg_eq_zero).mp; rw [neg_neg]
    exact eq
  · left
    apply eq_of_sub_eq_zero
    exact negeq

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

--#11
example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  constructor --2
  · intro h
    by_cases h' : P --2
    · right
      have : Q := h h'
      exact this
    · left
      exact h'
  · rintro (h | h) --2
    · intro h'
      exact absurd h' h --!!!W I guess because we have both P and ¬P, we can prove anything which includes Q
    · intro h'
      exact h
