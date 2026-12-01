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
  unfold abs
  rw[max_def]
  split_ifs with h
  · assumption
  · simp

theorem neg_le_abs (x : ℝ) : -x ≤ |x| := by
  unfold abs
  rw[max_def]
  split_ifs with h
  · simp
  · rw[not_le] at h
    apply le_of_lt at h
    assumption

theorem abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  unfold abs
  rw[max_def]
  rw[max_def]
  rw[max_def]
  split_ifs with h h1 h2 h3 h4 h5 h6
  · simp
  · simp?
    rw[not_le] at h2
    rw[neg_lt_self_iff] at h2
    apply le_of_lt
    assumption
  · simp?
    rw[not_le] at h1
    rw[neg_lt_self_iff] at h1
    apply le_of_lt
    assumption
  · rw[not_le] at h1
    rw[not_le] at h3
    simp? at h
    have h2 : x + y + x < y := by
      apply lt_of_le_of_lt h h3
    rw[add_comm] at h2
    rw[← add_assoc] at h2
    set a := -y with ha
    have h4 := add_lt_add_left h2 a
    rw[ha] at h4
    simp at h4
    rw[neg_lt_self_iff] at h1
    linarith
  · apply add_le_add h4 h5
  · rw[not_le] at h5
    apply add_le_add_left
    assumption
  · apply add_le_add_right
    assumption
  · rfl

theorem lt_abs : x < |y| ↔ x < y ∨ x < -y := by
  constructor
  · intro h
    unfold abs at h
    rw[max_def] at h
    split_ifs at h with h1
    · right
      assumption
    · left
      assumption
  · intro h
    unfold abs
    rw[max_def]
    split_ifs with h1
    · cases h with
      | inl h2 =>
        apply lt_of_lt_of_le h2 h1
      | inr h3 =>
        assumption
    · cases h with
      | inl h2 =>
        assumption
      | inr h3 =>
        rw[not_le] at h1
        apply lt_trans h3 h1

theorem abs_lt : |x| < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    constructor
    · unfold abs at h
      rw[max_def] at h
      split_ifs at h with h1
      · rw[neg_lt]
        assumption
      · rw[not_le] at h1
        rw[neg_lt]
        apply lt_trans h1 h
    · unfold abs at h
      rw[max_def] at h
      split_ifs at h with h1
      · apply lt_of_le_of_lt h1 h
      · assumption
  · intro h
    rcases h with ⟨h1, h2⟩
    unfold abs
    rw[max_def]
    split_ifs with h3
    · rw[neg_lt]
      assumption
    ·  assumption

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
  sorry

example {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have h1 : x^2 -1 = (x+1)*(x-1) := by
    rw[add_mul]
    rw[mul_sub]
    rw[mul_sub]
    simp
    linarith
  have h2 : x^2 -1 = 0 := by
    rw[h]
    simp
  set y := x + 1 with hy
  set z := x - 1 with hz
  have hy' : x = y - 1 := by
    rw[hy]
    simp
  have hz' : x = z + 1 := by
    rw[hz]
    simp
  nth_rw 1 [hz']
  rw[hy']
  simp?
  rw[h] at h1
  simp at h1
  rw[or_comm]
  assumption

example {x y : ℝ} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  set z := x + y with hz
  set w := x - y with hw
  have hz' : x = z - y := by
    rw[hz]
    simp
  have hw' : x = w + y := by
    rw[hw]
    simp
  have h1 : x^2 - y^2 = (x+y)*(x-y) := by
    rw[add_mul]
    rw[mul_sub]
    ring
  rw[h] at h1
  simp? at h1
  rw[← hz] at h1
  rw[← hw] at h1
  nth_rw 1 [hw']
  rw[hz']
  simp?
  rw[or_comm]
  assumption

section
variable {R : Type*} [CommRing R] [IsDomain R]
variable (x y : R)

example (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  sorry

example (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  sorry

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
  by_cases h1 : P
  · constructor
    · intro h
      apply h at h1
      right
      assumption
    · intro h
      cases h with
      | inl h2 =>
        apply h2 at h1
        tauto
      | inr h3 =>
        intro h4
        assumption
  · constructor
    · intro h
      left
      assumption
    · intro h h2
      cases h with
      | inl h3 =>
        apply h3 at h2
        tauto
      | inr h4 =>
        exact h4

