module
public import MIL.Common
public import Mathlib.Basic.Real.Basic

namespace C03S06

def ConvergesTo (s : ℕ → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

example : (fun x y : ℝ ↦ (x + y) ^ 2) = fun x y : ℝ ↦ x ^ 2 + 2 * x * y + y ^ 2 := by
  ext
  ring

example (a b : ℝ) : |a| = |a - b + b| := by
  congr
  ring

example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert! (mul_lt_mul_iff_left₀ _).2 h
  · rw [one_mul]
  exact lt_trans zero_lt_one h

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos
--1-------------------------------------------------------------------------------------------------------------------------------------------
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  intro n hn
  have hns : n ≥ Ns := by
    have h4 : max Ns Nt ≥ Ns := by
      rw[ge_iff_le]
      apply le_max_left
    apply ge_trans hn h4
  have hnt : n ≥ Nt := by
    have h5 : max Ns Nt ≥ Nt := by
      rw[ge_iff_le]
      apply le_max_right
    apply ge_trans hn h5
  apply hs at hns
  apply ht at hnt
  have he2 : ε = ε / 2 + ε / 2 := by
    linarith
  have h_abs1 : |s n + t n - (a + b)| = |(s n - a) + (t n - b)| := by
    ring
  rw[h_abs1]
  have h_abs2 : |s n - a + (t n - b)| ≤ |s n - a| + |t n - b| := by
    apply abs_add_le
  have h2 := add_lt_add_of_lt_of_lt hns hnt
  rw[← he2] at h2
  apply lt_of_le_of_lt h_abs2 h2
--2-----------------------------------------------------------------------------------------------------------------------------------------
theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) :
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0
  · convert convergesTo_const 0
    · rw [h]
      ring
    rw [h]
    ring
  have acpos : 0 < |c| := abs_pos.mpr h
  unfold ConvergesTo
  intro ε hε
  set σ := ε / |c| with ha
  have hcε : ε/|c| > 0 := by
    rw[gt_iff_lt]
    rw[gt_iff_lt] at hε
    rw[div_pos_iff]
    left
    constructor
    · assumption
    · assumption
  rcases cs (ε / |c|) hcε with ⟨N, h1⟩
  use N
  intro n hn
  simp?
  have h2 : c * s n - c * a = c * (s n - a) := by
    ring
  rw[h2]
  rw[abs_mul]
  have hae : ε = |c| * σ := by
    rw[ha]
    ring
    rw[mul_comm]
    rw[← mul_assoc]
    nth_rw 2 [mul_comm]
    have h6 : |c| * |c|⁻¹ = 1 := by
      rw[mul_inv_eq_one₀]
      intro h7
      linarith
    rw[h6]
    simp
  rw[hae]
  rw[mul_lt_mul_iff_right₀]
  · apply h1
    assumption
  · assumption
--3---------------------------------------------------------------------------------------------------------------------------------------------
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  unfold ConvergesTo at cs
  intro n hn
  have ha : |a|+1 > 0 := by
    rw[gt_iff_lt]
    have h1 : 0 ≤ |a| := by
      apply abs_nonneg
    have h2 : |a| < 1 + |a| := by
      rw[lt_add_iff_pos_left]
      linarith
    rw[add_comm]
    apply lt_of_le_of_lt h1 h2
  rcases cs (|a|+1) ha with ⟨N1, h1⟩
  have h2 : |s n| - |a| ≤ |s n - a| := by
    apply abs_sub_abs_le_abs_sub
  have h3 : |s n - a| < 1 := by
    apply h at hn
    assumption
  have h4 := lt_of_le_of_lt h2 h3
  apply lt_add_of_sub_right_lt at h4
  rw[add_comm] at h4
  assumption
--4---------------------------------------------------------------------------------------------------------------------------------------------------------
theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩
  use max N₀ N₁
  intro n hn
  have h1 : N₀ ≤ n := by
    have h2 : N₀ ≤ max N₀ N₁ := by
      apply le_max_left
    rw[ge_iff_le] at hn
    apply le_trans h2 hn
  have h2 : N₁ ≤ n := by
    have h3 : N₁ ≤ max N₀ N₁ := by
      apply le_max_right
    rw[ge_iff_le] at hn
    apply le_trans h3 hn
  simp?
  apply h₁ at h2
  apply h₀ at h1
  have h4 : |t n - 0| * |s n| < (ε / B) * B := by
    apply mul_lt_mul_of_nonneg h2 h1
    · apply abs_nonneg
    · apply abs_nonneg
  have h5 : ε = (ε / B) * B := by
    rw[mul_comm]
    rw[← mul_div_assoc]
    rw[mul_comm]
    rw[mul_div_assoc]
    rw[div_self]
    · simp?
    rw[ne_comm]
    apply ne_of_lt Bpos
  rw[← h5] at h4
  simp at h4
  rw[mul_comm]
  assumption

theorem convergesTo_mul {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n * t n) (a * b) := by
  have h₁ : ConvergesTo (fun n ↦ s n * (t n + -b)) 0 := by
    apply aux cs
    convert convergesTo_add ct (convergesTo_const (-b))
    ring
  have := convergesTo_add h₁ (convergesTo_mul_const b cs)
  convert convergesTo_add h₁ (convergesTo_mul_const b cs) using 1
  · ext; ring
  ring
--5--------------------------------------------------------------------------------------------------------------------------------------------------
theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by 
    rw[gt_iff_lt]
    rw[abs_pos]
    intro h
    contrapose! abne
    linarith
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by 
    apply hNa
    rw[ge_iff_le]
    unfold N
    apply le_max_left
  have absb : |s N - b| < ε := by 
    apply hNb
    rw[ge_iff_le]
    unfold N
    apply le_max_right
  have : |a - b| < |a - b| := by 
    have h1 : ε + ε = |a-b| := by
      unfold ε
      linarith
    nth_rw 2 [← h1]
    have h2 : |(s N - a) + (b - s N)| ≤ |s N - a| + |b - s N| := by
      apply abs_add_le
    simp? at h2
    rw[abs_sub_comm] at h2
    nth_rw 3 [abs_sub_comm] at h2
    have h3 : |s N - a| + |s N - b| < ε + ε := by
      apply add_lt_add_of_lt_of_lt absa absb
    apply lt_of_le_of_lt h2 h3
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end

