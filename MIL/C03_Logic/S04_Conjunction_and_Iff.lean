module
public import MIL.Common
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic

namespace C03S04

example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y := by
  constructor
  · assumption
  intro h
  apply h₁
  rw [h]

example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  ⟨h₀, fun h ↦ h₁ (by rw [h])⟩

example {x y : ℝ} (h₀ : x ≤ y) (h₁ : ¬y ≤ x) : x ≤ y ∧ x ≠ y :=
  have h : x ≠ y := by
    contrapose! h₁
    rw [h₁]
  ⟨h₀, h⟩

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  rcases h with ⟨h₀, h₁⟩
  contrapose! h₁
  exact le_antisymm h₀ h₁

example {x y : ℝ} : x ≤ y ∧ x ≠ y → ¬y ≤ x := by
  rintro ⟨h₀, h₁⟩ h'
  exact h₁ (le_antisymm h₀ h')

example {x y : ℝ} : x ≤ y ∧ x ≠ y → ¬y ≤ x :=
  fun ⟨h₀, h₁⟩ h' ↦ h₁ (le_antisymm h₀ h')

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  have ⟨h₀, h₁⟩ := h
  contrapose! h₁
  exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  cases h
  case intro h₀ h₁ =>
    contrapose! h₁
    exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  cases h
  next h₀ h₁ =>
    contrapose! h₁
    exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  match h with
    | ⟨h₀, h₁⟩ =>
        contrapose! h₁
        exact le_antisymm h₀ h₁

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x := by
  intro h'
  apply h.right
  exact le_antisymm h.left h'

example {x y : ℝ} (h : x ≤ y ∧ x ≠ y) : ¬y ≤ x :=
  fun h' ↦ h.right (le_antisymm h.left h')


#check Nat.dvd_antisymm

example {m n : ℕ} (h : m ∣ n ∧ m ≠ n) : m ∣ n ∧ ¬n ∣ m := by
  constructor
  . apply h.left -- Proves m|n
  have h₀ :=  Nat.dvd_antisymm h.left -- says n ∣ m → m = n (since we have m|n)
  by_contra h₁ -- assume n|m for contradiction
  have h₂ := h₀ h₁ -- applying h₀ to h₁ implies that m=n
  exact h.right h₂ -- h.right says that n ≠ m so this proves false



example : ∃ x : ℝ, 2 < x ∧ x < 4 :=
  ⟨5 / 2, by norm_num, by norm_num⟩

example (x y : ℝ) : (∃ z : ℝ, x < z ∧ z < y) → x < y := by
  rintro ⟨z, xltz, zlty⟩
  exact lt_trans xltz zlty

example (x y : ℝ) : (∃ z : ℝ, x < z ∧ z < y) → x < y :=
  fun ⟨_z, xltz, zlty⟩ ↦ lt_trans xltz zlty

example : ∃ x : ℝ, 2 < x ∧ x < 4 := by
  use 5 / 2
  constructor <;> norm_num

example : ∃ m n : ℕ, 4 < m ∧ m < n ∧ n < 10 ∧ Nat.Prime m ∧ Nat.Prime n := by
  use 5
  use 7
  norm_num

example {x y : ℝ} : x ≤ y ∧ x ≠ y → x ≤ y ∧ ¬y ≤ x := by
  rintro ⟨h₀, h₁⟩
  use h₀
  exact fun h' ↦ h₁ (le_antisymm h₀ h')

example {x y : ℝ} (h : x ≤ y) : ¬y ≤ x ↔ x ≠ y := by
  constructor
  · contrapose!
    rintro rfl
    rfl
  contrapose!
  exact le_antisymm h

example {x y : ℝ} (h : x ≤ y) : ¬y ≤ x ↔ x ≠ y :=
  ⟨fun h₀ h₁ ↦ h₀ (by rw [h₁]), fun h₀ h₁ ↦ h₀ (le_antisymm h h₁)⟩

#check Nat.dvd_antisymm
#check le_refl
#check le_antisymm
example {x y : ℝ} : x ≤ y ∧ ¬y ≤ x ↔ x ≤ y ∧ x ≠ y := by
  constructor
  . intro h
    constructor
    exact h.left
    intro hh
    have h₀:= le_refl y
    rw [hh] at h
    exact h.right h₀
  intro g
  constructor
  . exact g.left
  . intro gg
    have h₁:= le_antisymm g.left gg
    exact g.right h₁




#check eq_zero_of_pow_eq_zero

#check sq_nonneg

theorem aux {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 :=
  have h' : x ^ 2 = 0 := by
    have h₀ := sq_nonneg y
    have h₁ :=  sq_nonneg x
    linarith
  eq_zero_of_pow_eq_zero h'

example (x y : ℝ) : x ^ 2 + y ^ 2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  intro h
  have h₀:= aux h -- get x=0
  rw[add_comm] at h -- switch x and y in h
  have h₁ := aux h -- get y=0
  constructor -- need to prove x=0 and y=0, split it up
  exact h₀
  exact h₁
  intro h -- now need to prove x=0 and y=0 implies x^2+y^2=0
  rw[h.left, h.right] -- re-write x^2+y^2 with x=0 y=0
  linarith



section

example (x : ℝ) : |x + 3| < 5 → -8 < x ∧ x < 2 := by
  rw [abs_lt]
  intro h
  constructor <;> linarith

example : 3 ∣ Nat.gcd 6 15 := by
  rw [Nat.dvd_gcd_iff]
  constructor <;> norm_num

end

theorem not_monotone_iff {f : ℝ → ℝ} : ¬Monotone f ↔ ∃ x y, x ≤ y ∧ f x > f y := by
  rw [Monotone]
  push Not
  rfl

example : ¬Monotone fun x : ℝ ↦ -x := by
  rw[not_monotone_iff]
  use 1,2
  constructor --  now use linarith twice to prove 1 ≤ 2  and -1>-2
  . linarith
  . linarith

section
variable {α : Type*} [PartialOrder α]
variable (a b : α)

#check lt_iff_le_not_ge
example : a < b ↔ a ≤ b ∧ a ≠ b := by
  rw [lt_iff_le_not_ge]
  constructor
  . intro h
    constructor
    . exact h.left
    by_contra g
    have h₁ := le_refl b
    rw [g] at h
    exact h.right h₁
  . intro hh
    constructor
    . exact hh.left
    . by_contra gg
      have h₂ := le_antisymm hh.left gg
      exact hh.right h₂







end

section
variable {α : Type*} [Preorder α]
variable (a b c : α)

example : ¬a < a := by
  rw [lt_iff_le_not_ge]
  push Not -- turns the goal into a ≤ a → a ≤ a
  intro h -- introduces a ≤ a
  exact h -- a ≤ a proves a ≤ a (huge brain move)

#check lt_iff_le_not_ge
example : a < b → b < c → a < c := by
  simp only [lt_iff_le_not_ge]
  intro h g
  constructor
  . have h₀:= le_trans h.left g.left
    exact h₀
  intro hh
  have h₁ :=le_trans hh h.left
  exact g.right h₁

end
--------------------------
-- Extra rcases practice
-- 1. Basic ∧
example (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by
  rcases h with ⟨hp,hq⟩
  exact ⟨hq, hp⟩

-- 2. Three-way ∧ (use the flattened pattern)
example (P Q R : Prop) (h : P ∧ Q ∧ R) : R := by
  rcases h with ⟨hp,hq,hr⟩
  exact hr

-- 3. ↔ is "and-like" too
example (P Q : Prop) (h : P ↔ Q) (hq : Q) : P := by
  rcases h with ⟨hf,hb⟩
  exact hb hq

-- 4. Basic ∃
example (h : ∃ x : ℝ, x > 5) : ∃ y : ℝ, y > 4 := by
  rcases h with ⟨x, Px⟩
  use x
  linarith

-- 5. Basic ∨ (expect two goals!)
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  rcases h with hp|hq
  right
  exact hp
  left
  exact hq


-- 6. ∃ with an ∧ inside
example (h : ∃ x : ℝ, 0 < x ∧ x < 1) : ∃ x : ℝ, 0 < x := by
  rcases h with ⟨x, h0, h1⟩
  use x

-- 7. Nested: an ∨ inside an ∧ (do it in one rcases)
example (P Q R : Prop) (h : (P ∨ Q) ∧ R) : (P ∧ R) ∨ (Q ∧ R) := by
  rcases h with ⟨hpq, hr⟩
  rcases hpq with hp | hq
  left
  . exact ⟨hp, hr⟩
  right
  . exact ⟨hq, hr⟩


-- 8. Same as 5, but with rintro instead of intro + rcases
example (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro ss
  rcases ss with hp | hq
  right
  . exact hp
  left
  . exact hq

-- 9. The rfl pattern
example (n : ℕ) (h : ∃ m, n = m + 1) : 0 < n := by
  rcases h with ⟨x, Px⟩
  linarith

-- 10. Stretch: divisibility (a ∣ b unfolds to ∃ c, b = a * c)
example (a b c : ℕ) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  rcases h1 with ⟨xx, Pa⟩
  rcases h2 with ⟨yy, Pb⟩
  use xx * yy
  rw[← mul_assoc, ← Pa, ←Pb]
