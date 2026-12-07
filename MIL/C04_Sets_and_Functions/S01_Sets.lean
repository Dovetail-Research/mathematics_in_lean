module
public import Mathlib.Data.Nat.Prime.Basic
public import MIL.Common

section
variable {α : Type*}
variable (s t u : Set α)
open Set

#check mem_ofPred
example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  rw [subset_def, inter_def, inter_def]
  rw [subset_def] at h
  simp only [mem_ofPred] --Pretty nifty
  rintro x ⟨xs, xu⟩
  exact ⟨h x xs, xu⟩ --!!!W Replaced _ with x. Why use _ at all? It can only cause confusion

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  simp only [subset_def, mem_inter_iff] at *
  rintro x ⟨xs, xu⟩
  exact ⟨h _ xs, xu⟩

example (h : s ⊆ t) : s ∩ u ⊆ t ∩ u := by
  intro x xsu
  exact ⟨h xsu.1, xsu.2⟩ --!!!W I'm surprised xsu is so readily split into left and right like this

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

--#1
example : s ∩ t ∪ s ∩ u ⊆ s ∩ (t ∪ u) := by
  intro x hx
  rcases hx with xst | xsu --2
  · constructor --2
    · use xst.1 --!!!W Why exactly does this work? This isn't what I thought use did
    · left --!!!W So sometimes the interpreter is really smart
      use xst.2
  · constructor --2
    · use xsu.1
    · right
      use xsu.2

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

--#2
example : s \ (t ∪ u) ⊆ (s \ t) \ u := by
  rintro x ⟨xs, xntu⟩
  simp at xntu --!!!W Feels like cheating
  constructor --2
  · constructor --2
    · exact xs
    · exact xntu.1
  · exact xntu.2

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

--#3
example : s ∩ t = t ∩ s :=
    Subset.antisymm sorry sorry --!!!W The solution they have uses functions and I don't understand

--#4
example : s ∩ (s ∪ t) = s := by
  ext x
  simp only [mem_inter_iff]
  constructor --2
  · intro ⟨xs, xst⟩; exact xs
  · intro xs
    constructor --2
    · exact xs
    · left; exact xs

--#5
example : s ∪ s ∩ t = s := by
  sorry

--#6
example : s \ t ∪ t = s ∪ t := by
  sorry

--#7
example : s \ t ∪ t \ s = (s ∪ t) \ (s ∩ t) := by
  ext x; simp
  constructor --2
  · rintro hx
    rcases hx with xsnt | xtns --2
    · constructor --2
      · left; exact xsnt.1
      · intro xs xnt
        exact xsnt.2 xnt
    · constructor --2
      · right; exact xtns.1
      · intro xs xt
        exact xtns.2 xs
  · rintro ⟨hx1, hx2⟩
    rcases hx1 with xs | xt --2
    · left; constructor --2
      · exact xs
      · exact hx2 xs
    · right; constructor --2
      · exact xt
      · intro xs
        exact hx2 xs xt

def evens : Set ℕ :=
  { n | Even n }

def odds : Set ℕ :=
  { n | ¬Even n }

#check Nat.not_even_iff_odd
example : evens ∪ odds = univ := by
  rw [evens, odds]
  ext n
  -- simp
  simp [-Nat.not_even_iff_odd] --!!!W I don't really get what's happening here
  apply Classical.em

example (x : ℕ) (h : x ∈ (∅ : Set ℕ)) : False :=
  h

example (x : ℕ) : x ∈ (univ : Set ℕ) :=
  trivial

--#8
#check Nat.Prime.eq_two_or_odd
#check Nat.odd_iff
example : { n | Nat.Prime n } ∩ { n | n > 2 } ⊆ { n | ¬Even n } := by
  intro n; simp
  intro nPrime Twoltn
  have nPrime' : n = 2 ∨ n % 2 = 1 := Nat.Prime.eq_two_or_odd nPrime
  rcases nPrime' with nEqTwo | nOdd' --2
  · linarith --!!!W My savior!
  · exact Nat.odd_iff.mpr nOdd'

#print Prime

#print Nat.Prime

example (n : ℕ) : Prime n ↔ Nat.Prime n :=
  Nat.prime_iff.symm

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rw [Nat.prime_iff]
  exact h

example (n : ℕ) (h : Prime n) : Nat.Prime n := by
  rwa [Nat.prime_iff] --!!!W They really needed to elaborate on this. What does this mean?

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

--#9
example (h₀ : ∀ x ∈ t, ¬Even x) (h₁ : ∀ x ∈ t, Prime x) : ∀ x ∈ s, ¬Even x ∧ Prime x := by
  sorry

--#10
example (h : ∃ x ∈ s, ¬Even x ∧ Prime x) : ∃ x ∈ t, Prime x := by
  rcases h with ⟨x, xs, xNotEven, xPrime⟩
  use x; constructor --2
  · exact ssubt xs
  · exact xPrime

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

--#11
example : (s ∪ ⋂ i, A i) = ⋂ i, (A i ∪ s) := by --!!!W parentheses very unclear
  ext x; simp
  constructor --2
  · rintro xsUnion i
    rcases xsUnion with xs | xUnion --2
    · right; exact xs
    · left; exact xUnion i
  · rintro hx
    by_cases xs : x ∈ s --2 --!!! I don't like the authors' suggestion since this leaves opposite hypotheses with the same name
    · left; exact xs
    · right; intro i
      rcases hx i with xUnion | xs' --2
      · exact xUnion
      · contradiction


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

--#12
#check Nat.exists_infinite_primes
#check mem_ofPred
example : (⋃ p ∈ primes, { x | x ≤ p }) = univ := by
  apply eq_univ_of_forall
  intro x
  simp
  rcases Nat.exists_infinite_primes x with ⟨p, xlep, pPrime⟩ --!!!W rcases is good for introducing theorems as hypotheses in general
  use p
  exact ⟨pPrime, xlep⟩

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
