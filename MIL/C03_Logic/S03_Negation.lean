module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S03

section
variable (a b : ℝ)

example (h : a < b) : ¬b < a := by
  intro h'
  have : a < a := lt_trans h h'
  apply lt_irrefl a this --a < a -> false. Give it the value (a) and they hyp (this)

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
  linarith --linarith can return "false"

--#1
example (h : ∀ a, ∃ x, f x < a) : ¬FnHasLb f :=by
  intro fHasLowerBound
  rcases fHasLowerBound with ⟨c, fHasLowerBoundc⟩
  rcases h c with ⟨x, hx⟩
  have : f x ≥ c := fHasLowerBoundc x
  linarith

--#2
example : ¬FnHasUb fun x ↦ x := by
  intro fHasUpperBound --solution uses rintro which skips having to replace this hypothesis
  rcases fHasUpperBound with ⟨c, fHasUpperBoundc⟩
  have : c + 1 ≤ c := fHasUpperBoundc (c + 1) --!!!W Here we can take a forward step. is there a way to do it with a backward step?
  linarith

#check (not_le_of_gt : a > b → ¬a ≤ b)
#check (not_lt_of_ge : a ≥ b → ¬a < b)
#check (lt_of_not_ge : ¬a ≥ b → a < b)
#check (le_of_not_gt : ¬a > b → a ≤ b)

--#3
example (h : Monotone f) (h' : f a < f b) : a < b := by
  apply lt_of_not_ge
  intro h''
  have h''' : f b ≤ f a := h h''
  linarith

--#4
example (h : a ≤ b) (h' : f b < f a) : ¬Monotone f := by
  intro h''
  have h''' : f a ≤ f b := h'' h
  linarith

--#5
example : ¬∀ {f : ℝ → ℝ}, Monotone f → ∀ {a b}, f a ≤ f b → a ≤ b := by
  intro h
  let f := fun x : ℝ ↦ (0 : ℝ)
  have monof : Monotone f := by
    intro a b aleb
    rfl --!!!W I don't quite understand what this line is doing
  have h' : f 1 ≤ f 0 := le_refl _
  have h'' : (1 : ℝ) ≤ 0 := h monof h' --!!!W Got a terrible error message on this before specifying 1 is an element of ℝ
  linarith

--#6
example (x : ℝ) (h : ∀ ε > 0, x < ε) : x ≤ 0 := by
  apply le_of_not_gt; intro h'
  have : x < x := h x h'
  linarith

end

section
variable {α : Type*} (P : α → Prop) (Q : Prop)

--#7
example (h : ¬∃ x, P x) : ∀ x, ¬P x := by
  intro x Px
  apply h --That's funky!
  use x

--#8
example (h : ∀ x, ¬P x) : ¬∃ x, P x := by
  rintro ⟨x, Px⟩
  exact h x Px

--#9
example (h : ¬∀ x, P x) : ∃ x, ¬P x := by --!!!W impossible with current tools. Authors are assholes for not marking solution file
  by_contra h'
  apply h; intro x
  by_contra h''
  apply h'
  use x

--#10
example (h : ∃ x, ¬P x) : ¬∀ x, P x := by
  intro h'
  rcases h with ⟨x, nPx⟩
  have : P x := h' x
  apply nPx
  exact this

example (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  by_contra h'
  apply h
  intro x
  show P x
  by_contra h''
  exact h' ⟨x, h''⟩

--#11
example (h : ¬¬Q) : Q := by
  by_contra nQ
  apply h
  exact nQ

--#12
example (h : Q) : ¬¬Q := by
  intro nQ
  exact nQ h --h : Q is implication used in nQ, that's why nQ comes first

end

section
variable (f : ℝ → ℝ)

--#13
example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  intro a
  by_contra noX
  apply h
  use a
  intro b
  apply le_of_not_gt
  intro aLeqfb
  apply noX --!!!W This feels so roundabout since we introduced it ourselves earlier
  use b

example (h : ¬∀ a, ∃ x, f x > a) : FnHasUb f := by
  push Not at h
  exact h

example (h : ¬FnHasUb f) : ∀ a, ∃ x, f x > a := by
  dsimp only [FnHasUb, FnUb] at h
  push Not at h
  exact h

--#14
example (h : ¬Monotone f) : ∃ x y, x ≤ y ∧ f y < f x := by
  dsimp only [Monotone] at h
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
