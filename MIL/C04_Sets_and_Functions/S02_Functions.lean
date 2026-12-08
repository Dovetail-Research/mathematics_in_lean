module
public import MIL.Common
public import Mathlib.Data.Set.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

variable {α β : Type*}
variable (f : α → β)
variable (s t : Set α)
variable (u v : Set β)

open Function
open Set

example : f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v := by
  ext
  rfl

example : f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y; constructor
  · rintro ⟨x, xs | xt, rfl⟩ --!!!W Why do we use rfl here? Can be replaced with xeq just fine. Is it because we don't need this specific hypothesis for the proof?
    · left
      use x, xs --!!!W I'm a bit surprised this line works. We don't need the lemma that says x ∈ s implies f x ∈ f '' s?
    right
    use x, xt
  rintro (⟨x, xs, rfl⟩ | ⟨x, xt, rfl⟩)
  · use x, Or.inl xs
  use x, Or.inr xt

example : s ⊆ f ⁻¹' (f '' s) := by
  intro x xs
  show f x ∈ f '' s
  use x, xs

--#1
#check mem_image_of_mem
example : f '' s ⊆ v ↔ s ⊆ f ⁻¹' v :=by
  constructor --2
  · intro sImageInv x xs
    show f x ∈ v
    apply sImageInv
    use x, xs
  · intro sInPreimagev y yImageOfs
    dsimp [HasSubset.Subset, Set.Subset, Set.preimage] at sInPreimagev
    rcases yImageOfs with ⟨x, xs, fxIsy⟩
    rw [← fxIsy]
    exact sInPreimagev xs

--#2
example (h : Injective f) : f ⁻¹' (f '' s) ⊆ s := by
  intro x ⟨y, ys, fxeqy⟩ --!!!W Stolen from solution. I can't easily see why this works the way it does
  have : x = y := h fxeqy.symm --!!!W .symm is pretty nifty way to get b=a from a=b
  rw [this]
  exact ys

--#3
example : f '' (f ⁻¹' u) ⊆ u := by
  rintro y ⟨x, xInPreim_u, fxeqy⟩
  rw [← fxeqy]
  exact xInPreim_u

--#4
example (h : Surjective f) : u ⊆ f '' (f ⁻¹' u) := by
  intro y y_in_u
  unfold Surjective at h; simp
  rcases h y with ⟨x, f_x_eq_y⟩
  use x
  constructor --2
  · rw [f_x_eq_y]; exact y_in_u
  · exact f_x_eq_y

--#5
example (h : s ⊆ t) : f '' s ⊆ f '' t := by
  sorry

--#6
example (h : u ⊆ v) : f ⁻¹' u ⊆ f ⁻¹' v := by
  sorry

--#7
example : f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  ext x --!!!W Why does ext work here but intro doesn't?
  -- rfl --Cheating
  constructor --2
  · intro hx
    rcases hx with fxInu | fxInv --2
    · left; exact fxInu
    · right; exact fxInv
  · intro hx
    rcases hx with x_in_f_inv_u | x_in_f_inv_v --2
    · left; exact x_in_f_inv_u
    · right; exact x_in_f_inv_v

--#8
example : f '' (s ∩ t) ⊆ f '' s ∩ f '' t := by
  sorry

--#9
example (h : Injective f) : f '' s ∩ f '' t ⊆ f '' (s ∩ t) := by
  sorry

--#10
example : f '' s \ f '' t ⊆ f '' (s \ t) := by
  sorry

--#11
example : f ⁻¹' u \ f ⁻¹' v ⊆ f ⁻¹' (u \ v) := by
  sorry

--#12
example : f '' s ∩ v = f '' (s ∩ f ⁻¹' v) := by
  sorry

--#13
example : f '' (s ∩ f ⁻¹' u) ⊆ f '' s ∩ u := by
  sorry

--#14
example : s ∩ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∩ u) := by
  sorry

--#15
example : s ∪ f ⁻¹' u ⊆ f ⁻¹' (f '' s ∪ u) := by
  sorry

variable {I : Type*} (A : I → Set α) (B : I → Set β)

--#16
example : (f '' ⋃ i, A i) = ⋃ i, f '' A i := by
  ext y; simp
  constructor --2
  · intro hx
    rcases hx with ⟨x, hi, f_x_eq_y⟩
    rcases hi with ⟨i, x_in_Ai⟩
    use i, x
  · intro ⟨i, ⟨x, x_in_AI, f_x_eq_y⟩⟩ --!!!W Can be done just as well with separate intro and rcases lines, but is easy to compress
    -- intro hi
    -- rcases hi with ⟨i, hx⟩
    -- rcases hx with ⟨x, x_in_Ai, f_x_eq_y⟩
    use x
    constructor --2
    · use i
    · trivial

--#17
example : (f '' ⋂ i, A i) ⊆ ⋂ i, f '' A i := by
  sorry

--#18
example (i : I) (injf : Injective f) : (⋂ i, f '' A i) ⊆ f '' ⋂ i, A i := by
  intro y
  simp
  intro hx
  have hx_for_i : ∃ x ∈ A i, f x = y := hx i
  rcases hx_for_i with ⟨xi, xi_in_Ai, f_xi_eq_y⟩
  use xi; constructor --2
  · intro j
    have : ∃ xj ∈ A j, f xj = y := hx j
    rcases this with ⟨xj, xj_in_Aj, f_xj_eq_y⟩
    have f_xi_eq_f_xj : f xi = f xj := by rw [f_xi_eq_y, f_xj_eq_y]
    have xi_eq_xj : xi = xj := injf f_xi_eq_f_xj
    rw [xi_eq_xj]
    exact xj_in_Aj
  · exact f_xi_eq_y

--#19
example : (f ⁻¹' ⋃ i, B i) = ⋃ i, f ⁻¹' B i := by
  sorry

--#20 --!!!W given solution is cop out
example : (f ⁻¹' ⋂ i, B i) = ⋂ i, f ⁻¹' B i := by
  ext x; constructor --2
  · simp
  · simp

example : InjOn f s ↔ ∀ x₁ ∈ s, ∀ x₂ ∈ s, f x₁ = f x₂ → x₁ = x₂ :=
  Iff.refl _

end

section

open Set Real

example : InjOn log { x | x > 0 } := by
  intro x xpos y ypos e
  calc
    x = exp (log x) := by rw [exp_log xpos]
    _ = exp (log y) := by rw [e]
    _ = y := by rw [exp_log ypos]

example : range exp = { y | y > 0 } := by
  ext y; constructor
  · rintro ⟨x, rfl⟩
    apply exp_pos
  intro ypos
  use log y
  rw [exp_log ypos]

--#21
example : InjOn sqrt { x | x ≥ 0 } := by
  intro x₁ hx₁ x₂ hx₂ sqrt_eq
  calc
    x₁ = (sqrt x₁) * (sqrt x₁) := (Real.mul_self_sqrt hx₁).symm
    _ = (sqrt x₂) * (sqrt x₂) := by rw [sqrt_eq]
    _ = x₂ := by rw [Real.mul_self_sqrt hx₂]

--#22
example : InjOn (fun x ↦ x ^ 2) { x : ℝ | x ≥ 0 } := by
  sorry

--#23
#check sqrt_nonneg --!!!W how does this handle sqrt of negatives?
example : sqrt '' { x | x ≥ 0 } = { y | y ≥ 0 } := by
  ext x; simp; constructor --2
  · intro hx
    rcases hx with ⟨x₁, zero_leq_x₁, sqrt_x₁_eq_x⟩
    rw [← sqrt_x₁_eq_x]
    apply sqrt_nonneg
  · intro zero_leq_x
    use x * x
    constructor --2
    · apply mul_self_nonneg
    · rw [sqrt_mul_self_eq_abs]
      exact abs_of_nonneg zero_leq_x

--#24
example : (range fun x ↦ x ^ 2) = { y : ℝ | y ≥ 0 } := by
  ext y; constructor --2
  · rintro ⟨x, rfl⟩
    apply pow_two_nonneg x --!!!W Why do we need argument x here when it was unneeded in example before #21?
  · intro y_nonneg
    use sqrt y
    simp
    rw [pow_two]
    rw [mul_self_sqrt y_nonneg]

end

section
variable {α β : Type*} [Inhabited α]

#check (default : α)

variable (P : α → Prop) (h : ∃ x, P x)

#check Classical.choose h

example : P (Classical.choose h) :=
  Classical.choose_spec h

noncomputable section

open Classical

def inverse (f : α → β) : β → α := fun y : β ↦
  if h : ∃ x, f x = y then Classical.choose h else default

theorem inverse_spec {f : α → β} (y : β) (h : ∃ x, f x = y) : f (inverse f y) = y := by
  rw [inverse, dite_eq_left h] --!!!W dite?
  exact Classical.choose_spec h

variable (f : α → β)

open Function

--#25
example : Injective f ↔ LeftInverse (inverse f) f := by
  constructor --2
  · intro inj_f
    unfold LeftInverse; unfold inverse
    intro x
    have h : ∃ x_1, f x_1 = f x := by use x
    rw [dite_eq_left h]
    have : f (choose h) = f x := Classical.choose_spec h
    exact inj_f this
  · unfold LeftInverse
    intro hf a b f_a_eq_f_b
    have hfa : inverse f (f a) = a := hf a
    have hfb : inverse f (f b) = b := hf b
    rw [← hfa, f_a_eq_f_b, hfb]

--#26
example : Surjective f ↔ RightInverse (inverse f) f :=
  sorry

end

section
variable {α : Type*}
open Function

--#27 --!!!W They didn't exactly leave us a lot to do
theorem Cantor : ∀ f : α → Set α, ¬Surjective f := by
  intro f surjf
  let S := { i | i ∉ f i }
  rcases surjf S with ⟨j, h⟩
  have h₁ : j ∉ f j := by
    intro h'
    have : j ∉ f j := by rwa [h] at h'
    contradiction
  have h₂ : j ∈ S := by
    unfold S
    exact h₁
  have h₃ : j ∉ S := by
    rw [← h]; exact h₁
  contradiction

-- COMMENTS: TODO: improve this
end
