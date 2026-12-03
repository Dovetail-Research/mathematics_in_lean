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

#check abs_of_nonneg
#check abs_of_neg
theorem le_abs_self (x : ℝ) : x ≤ |x| := by
  cases le_or_gt 0 x
  case inl h0 =>
    . have h1 := abs_of_nonneg h0
      have h2 := le_refl x
      rw[h1]
  case inr h3 =>
    . have h4 := abs_of_neg h3
      rw[h4]
      linarith




theorem neg_le_abs (x : ℝ) : -x ≤ |x| := by
  cases le_or_gt 0 x
  case inl h0 =>
    . have h1 := abs_of_nonneg h0
      linarith
  case inr h2 =>
    . have h3:= abs_of_neg h2
      linarith


#check add_nonneg
#check le_abs_self
#check add_le_add
theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  cases le_or_gt 0 (x+y)
  case inl h0 =>
    have h1:= le_abs_self x
    have h2:= le_abs_self y
    have h3:= abs_of_nonneg h0
    rw[h3]
    have h4 := add_le_add h1 h2
    exact h4
  case inr h5 =>
    have h6 := abs_of_neg h5
    have h1:= le_abs_self x
    have h2:= le_abs_self y
    rw[h6]
    have h7 := le_abs_self (-x)
    rw[abs_neg] at h7
    have h8 := le_abs_self (-y)
    rw[abs_neg] at h8
    linarith





#check sq_nonneg
theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  rcases le_or_gt x y
  sorry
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
#check sq_nonneg
#check add_nonneg
example {z : ℝ} (h : ∃ x y, z = x ^ 2 + y ^ 2 ∨ z = x ^ 2 + y ^ 2 + 1) : z ≥ 0 := by
  rcases h with ⟨x,y,h1|h2⟩
  . have h3 := sq_nonneg x
    have h4 := sq_nonneg y
    have h5 := add_nonneg h3 h4
    rw[← h1] at h5
    exact h5
  . have h3 := sq_nonneg x
    have h4 := sq_nonneg y
    have h5 := add_nonneg h3 h4
    linarith

#check eq_zero_or_eq_zero_of_mul_eq_zero
example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h0: (x - 1) * (x + 1) = 0 := by linarith
  cases eq_zero_or_eq_zero_of_mul_eq_zero h0
  case inl h1 =>
    left
    linarith
  case inr h2 =>
    right
    linarith





#check eq_zero_or_eq_zero_of_mul_eq_zero
example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have h0 : (x+y)*(x-y) = 0 := by linarith
  cases eq_zero_or_eq_zero_of_mul_eq_zero h0
  case inl h1 =>
    right
    linarith
  case inr h2 =>
    left
    linarith



section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

#check add_eq_zero
example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h0: (x - 1) * (x + 1) = x^2 -1 := by ring
  rw[h] at h0
  have hh0: (x - 1) * (x + 1)=0 := by ring ; rw[h] ; ring
  cases eq_zero_or_eq_zero_of_mul_eq_zero hh0
  case inl h1 =>
    left
    rw[sub_eq_zero] at h1
    exact h1
  case inr h2 =>
    right
    exact?


example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have h0 : (x+y)*(x-y) = 0 := by rw[h] ; ring
  cases eq_zero_or_eq_zero_of_mul_eq_zero h0
  case inl h1 =>
    right
    rw[add_eq_zero_iff_eq_neg] at h1
    exact h1
  case inr h2 =>
    left
    rw[sub_eq_zero] at h2
    exact h2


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

#check  Or.neg_resolve_left
example (P Q : Prop) : P → Q ↔ ¬P ∨ Q := by
  by_cases h: P
  . constructor
    intro a
    right
    . exact a h
    intro b
    intro c
    rcases b with d|e
    . exact absurd c d
    . exact e
  . constructor
    intro a
    left
    exact h
    intro b
    intro c
    exact absurd c h
