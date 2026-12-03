module
public import Mathlib.Data.Nat.Prime.Basic
public import MIL.Common

section
variable {α : Type*}
variable (s t u : Set α)
open Set

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  rw [subset_def, inter_def, inter_def]
  rw [subset_def] at h
  simp only [mem_ofPred]
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  simp only [subset_def, mem_inter_iff] at *
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  intro x xsu
  exact ⟨h xsu.1, xsu.2⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u :=
  fun _x ⟨xs, xu⟩ ↦ ⟨h xs, xu⟩

example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  intro x hx
  have xs : x ∈ s := hx.1
  have xtu : x ∈ t ∪ u := hx.2
  rcases xtu with xt | xu
  · left
    show x ∈ s ∩ t
    exact ⟨xs, xt⟩
  · right
    show x ∈ s ∩ u
    exact ⟨xs, xu⟩

example : s ∩ (t ∪ u) ⊆ s ∩ t ∪ s ∩ u := by
  rintro x ⟨xs, xt | xu⟩
  · left; exact ⟨xs, xt⟩
  · right; exact ⟨xs, xu⟩
--1---------------------------------------------------------------------------------------------------------
example : s ∩ t ∪ s ∩ u ⊆ s ∩ (t ∪ u) := by
  rw[subset_def,Set.union_def, Set.union_def, inter_def, inter_def, inter_def]
  simp only [mem_ofPred]
  intro x h
  rcases h with ⟨h1, h2⟩
  | h3
  constructor
  · assumption
  · left
    assumption
  rcases h3 with ⟨h1, h2⟩
  constructor
  · assumption
  · right
    assumption
example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  intro x xstu
  have xs : x ∈ s := xstu.1.1
  have xnt : x ∉ t := xstu.1.2
  have xnu : x ∉ u := xstu.2
  constructor
  · exact xs
  intro xtu
  -- x ∈ t ∨ x ∈ u
  rcases xtu with xt | xu
  · show False; exact xnt xt
  · show False; exact xnu xu

example : (s \ t) \ u ⊆ s \ (t ∪ u) := by
  rintro x ⟨⟨xs, xnt⟩, xnu⟩
  use xs
  rintro (xt | xu) <;> contradiction
--2-------------------------------------------------------------------------------------------------------
example : s \ (t ∪ u) ⊆ (s \ t) \ u := by
  intro x
  rw[Set.mem_sdiff, Set.mem_sdiff, Set.mem_sdiff, Set.mem_union]
  intro h
  rcases h with ⟨h1, h2⟩
  simp? at h2
  rcases h2 with ⟨h3, h4⟩
  constructor
  · constructor
    · assumption
    · assumption
  · assumption

example : s ∩ t = t ∩ s := by
  ext x
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨xs, xt⟩; exact ⟨xt, xs⟩
  · rintro ⟨xt, xs⟩; exact ⟨xs, xt⟩

example : s ∩ t = t ∩ s :=
  Set.ext fun _x ↦ ⟨fun ⟨xs, xt⟩ ↦ ⟨xt, xs⟩, fun ⟨xt, xs⟩ ↦ ⟨xs, xt⟩⟩

example : s ∩ t = t ∩ s := by ext x; simp [and_comm]

example : s ∩ t = t ∩ s := by
  apply Subset.antisymm
  · rintro x ⟨xs, xt⟩; exact ⟨xt, xs⟩
  · rintro x ⟨xt, xs⟩; exact ⟨xs, xt⟩

--3--------------------------------------------------------------------------------------------------------

example : s ∩ t = t ∩ s :=
    rw[inter_def, inter_def]
  ext x
  simp only [mem_ofPred]
  rw[and_comm]

--4--------------------------------------------------------------------------------------------------
example : s ∩ (s ∪ t) = s := by
  rw[inter_def, Set.union_def]
  ext h
  simp only [mem_ofPred]
  constructor
  · intro h2
    rcases h2 with ⟨h3, h4⟩
    assumption
  · intro h2
    constructor
    · assumption
    · left
      assumption
--5---------------------------------------------------------------------------------------------

example : s ∪ s ∩ t = s := by
  rw[inter_def, Set.union_def]
  ext h
  simp only [mem_ofPred]
  constructor
  · intro h2
    cases h2 with
      | inl h3 =>
        assumption
      | inr h4 =>
        exact h4.left
  · intro h2
    left
    assumption
--6----------------------------------------------------------------------------------------------------------
example : s \ t ∪ t = s ∪ t := by
  rw[Set.union_def, Set.union_def]
  ext x
  simp only [mem_ofPred]
  rw[Set.mem_sdiff]
  constructor
  · intro h2
    cases h2 with
    | inl h3 =>
      left
      exact h3.left
    | inr h4 =>
      right
      assumption
  · intro h2
    by_cases h3 : x ∈ t
    · right
      assumption
    · left
      constructor
      · cases h2 with
        | inl h4 =>
          assumption
        | inr h5 =>
          apply h3 at h5
          tauto
      · assumption
--7-----------------------------------------------------------------------------------------------------------
example : s \ t ∪ t \ s = (s ∪ t) \ (s ∩ t) := by
  rw[Set.union_def, Set.union_def, inter_def]
  ext x
  simp only [mem_ofPred]
  rw[Set.mem_sdiff, Set.mem_sdiff, Set.mem_sdiff]
  simp only [mem_ofPred]
  simp?
  constructor
  · intro h
    cases h with
    | inl h1 =>
      constructor
      · left
        exact h1.left
      · intro h2
        exact h1.right
    | inr h2 =>
      constructor
      · right
        exact h2.left
      · intro h3
        apply h2.right at h3
        tauto
  · intro h
    rcases h with ⟨h1, h2⟩
    by_cases h3 : x ∈ s
    · left
      constructor
      · assumption
      · apply h2 at h3
        assumption
    · right
      constructor
      · cases h1 with
        | inl h5 =>
          tauto
        | inr h6 =>
          assumption
      · assumption

def evens : Set ℕ :=
  { n | Even n }

def odds : Set ℕ :=
  { n | ¬Even n }

example : evens ∪ odds = univ := by
  rw [evens, odds]
  ext n
  simp [-Nat.not_even_iff_odd]
  apply Classical.em

example (x : ℕ) (h : x ∈ (∅ : Set ℕ)) : False :=
  h

example (x : ℕ) : x ∈ (univ : Set ℕ) :=
  trivial
--8----------------------------------------------------------------------------------------------------------------------
example : { n | Nat.Prime n } ∩ { n | n > 2 } ⊆ { n | ¬Even n } := by
  rw[subset_def, inter_def]
  intro x
  simp?
  intro h h1
  apply Nat.Prime.eq_two_or_odd at h
  cases h with
  | inl h2 =>
    linarith
  | inr h3 =>
    rw[Nat.odd_iff]
    assumption

#print Prime

#print Nat.Prime

example (n : ℕ) : Prime n ↔ Nat.Prime n :=
  Nat.prime_iff.symm

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rw [Nat.prime_iff]
  exact h

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rwa [Nat.prime_iff]

end

section

variable (s t : Set ℕ)

example (h₀ : ∀ x ∈ s, ¬Even x) (h₁ : ∀ x ∈ s, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  intro x xs
  constructor
  · apply h₀ x xs
  apply h₁ x xs

example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ s, Prime x := by
  rcases h with ⟨x, xs, _, prime_x⟩
  use x, xs

section
variable (ssubt : s ⊆ t)

example (h₀ : ∀ x ∈ t, ¬Even x) (h₁ : ∀ x ∈ t, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  sorry

example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ t, Prime x := by
  sorry

end

end

section
variable {α I : Type*}
variable (A B : I → Set α)
variable (s : Set α)

open Set

example : (s ∩ ⋃ i, A i) = ⋃ i, A i ∩ s := by
  ext x
  simp only [mem_inter_iff, mem_iUnion]
  constructor
  · rintro ⟨xs, ⟨i, xAi⟩⟩
    exact ⟨i, xAi, xs⟩
  rintro ⟨i, xAi, xs⟩
  exact ⟨xs, ⟨i, xAi⟩⟩

example : (⋂ i, A i ∩ B i) = (⋂ i, A i) ∩ ⋂ i, B i := by
  ext x
  simp only [mem_inter_iff, mem_iInter]
  constructor
  · intro h
    constructor
    · intro i
      exact (h i).1
    intro i
    exact (h i).2
  rintro ⟨h1, h2⟩ i
  constructor
  · exact h1 i
  exact h2 i


example : (s ∪ ⋂ i, A i) = ⋂ i, A i ∪ s := by
  sorry

def primes : Set ℕ :=
  { x | Nat.Prime x }

example : (⋃ p ∈ primes, { x | p ^ 2 ∣ x }) = { x | ∃ p ∈ primes, p ^ 2 ∣ x } :=by
  ext
  rw [mem_iUnion₂]
  simp

example : (⋃ p ∈ primes, { x | p ^ 2 ∣ x }) = { x | ∃ p ∈ primes, p ^ 2 ∣ x } := by
  ext
  simp

example : (⋂ p ∈ primes, { x | ¬p ∣ x }) ⊆ { x | x = 1 } := by
  intro x
  contrapose!
  simp
  apply Nat.exists_prime_and_dvd

example : (⋃ p ∈ primes, { x | x ≤ p }) = univ := by
  sorry

end

section

open Set

variable {α : Type*} (s : Set (Set α))

example : ⋃₀ s = ⋃ t ∈ s, t := by
  ext x
  rw [mem_iUnion₂]
  simp

example : ⋂₀ s = ⋂ t ∈ s, t := by
  ext x
  rw [mem_iInter₂]
  rfl

end

