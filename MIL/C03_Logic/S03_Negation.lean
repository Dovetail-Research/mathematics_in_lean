module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

example (h : a < b) : ¬b < a := by
  intro h'
  have : a < a := lt_trans h h'
  apply lt_irrefl a this

def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

def FnHasUb (f : ℝ → ℝ) :=
  ∃ a, FnUb f a

def FnHasLb (f : ℝ → ℝ) :=
  ∃ a, FnLb f a

variable (f : ℝ → ℝ)

example (h : ∀ a, ∃ x, f x > a) : ¬FnHasUb f := by
  intro fnub
  rcases fnub with ⟨a, fnuba⟩
  rcases h a with ⟨x, hx⟩
  have : f x ≤ a := fnuba x
  linarith

example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f := by
  intro fnlb
  rcases fnlb with ⟨b, fnlbb⟩
  rcases h b with ⟨x, hx⟩
  have : b ≤ f x := fnlbb x
  linarith

example : ¬FnHasUb fun x ↦ x := by
  intro fnub
  rcases fnub with ⟨b, fnlbb⟩
  have b1leb := fnlbb (b + 1)
  simp at b1leb
  linarith

#check (not_le_of_gt : a > b → ¬a ≤ b)
#check (not_lt_of_ge : a ≥ b → ¬a < b)
#check (lt_of_not_ge : ¬a ≥ b → a < b)
#check (le_of_not_gt : ¬a > b → a ≤ b)

example (h : Monotone f) (h' : f a < f b) : a < b := by
  have hnfagefb : ¬ f a ≥ f b := not_le_of_gt h'
  have hnageb : ¬ a ≥ b := fun ha => hnfagefb (h ha)
  exact lt_of_not_ge hnageb


example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  intro hm
  have hfalefb : f a ≤ f b := hm h
  exact not_lt_of_ge hfalefb h'


example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b}, f a ≤ f b → a ≤ b := by
  intro h
  let f := fun x : ℝ ↦ (0 : ℝ)
  have monof : Monotone f := by
    intro a b haleb
    simp [f]
  have h' : f 1 ≤ f 0 := le_refl _
  have : (1 : ℝ) ≤ 0 := h monof h'
  linarith


example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  apply le_of_not_gt
  intro h0ltx
  have : x < x := h x h0ltx
  linarith
end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  intro x px
  exact h ⟨x, px⟩

example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  intro he
  rcases he with ⟨x, px⟩
  exact h x px

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra hne
  have : ∀ (x : α), P x := by
    intro x
    by_contra hpx
    exact hne ⟨x, hpx⟩
  exact h this

example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  intro hf
  rcases h with ⟨x, npx⟩
  exact npx (hf x)

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  exact h' ⟨x, h''⟩

example (h : ¬¬Q) : Q := by
  by_contra hnq
  exact h hnq

example (h : Q) : ¬¬Q := by
  -- exact not_not.mpr h
  intro hq
  exact hq h

end

section
variable (f : ℝ → ℝ)

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  intro a
  by_contra hne
  have : ∀ x, f x ≤ a := by
    intro x
    by_contra hnfxlea
    exact hne ⟨x, lt_of_not_ge hnfxlea⟩
  have hub : FnHasUb f := ⟨a, this⟩
  exact h hub

example (h : ¬∀ a, ∃ x, f x > a) : FnHasUb f := by
  push Not at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push Not at h
  exact h

example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  rw [Monotone] at h
  push Not at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  contrapose! h
  exact h

example (x : ℝ) (h : ∀ ε > 0, x ≤ ε) : x ≤ 0 := by
  contrapose! h
  use x / 2
  constructor <;> linarith

end

section
variable (a : ℕ)

example (h : 0 < 0) : a > 37 := by
  exfalso
  apply lt_irrefl 0 h

example (h : 0 < 0) : a > 37 :=
  absurd h (lt_irrefl 0)

example (h : 0 < 0) : a > 37 := by
  have h' : ¬0 < 0 := lt_irrefl 0
  contradiction

end
