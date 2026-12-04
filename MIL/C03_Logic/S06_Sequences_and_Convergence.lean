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
  congr --!!!W What if we needed to show -left = +right? Would congr know not to remove abs in that case? If it knows what we need, why doesn't congr just finish the proof on its own?
  ring

#check mul_lt_mul_iff_left₀
example {a : ℝ} (h : 1 < a) : a < a * a := by
  convert! (mul_lt_mul_iff_left₀ _).2 h --!!!W This seems terrible for readability
  · rw [one_mul]
  exact lt_trans zero_lt_one h

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _x : ℕ ↦ a) a := by
  intro ε εpos
  use 0
  intro n nge
  rw [sub_self, abs_zero]
  apply εpos

--#1
theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
      (cs : ConvergesTo s a) (ct : ConvergesTo t b) :
    ConvergesTo (fun n ↦ s n + t n) (a + b) := by
  intro ε εpos
  dsimp -- this line is not needed but cleans up the goal a bit.
  have ε2pos : 0 < ε / 2 := by linarith
  rcases cs (ε / 2) ε2pos with ⟨Ns, hs⟩
  rcases ct (ε / 2) ε2pos with ⟨Nt, ht⟩
  use max Ns Nt
  intro n nBig
  have h : |s n - a + (t n - b)| = |s n + t n - (a + b)| := by
    apply congrArg abs --!!!W Gemini told me this. I guess this is effectively the proof a = b → |a| = |b|
    ring
  rw [← h]
  have ngeNs : n ≥ Ns := le_of_max_le_left nBig
  have ngeNt : n ≥ Nt := le_of_max_le_right nBig

  have sClose : |s n - a| < ε / 2 := hs n ngeNs
  have tClose : |t n - b| < ε / 2 := ht n ngeNt
  have sumClose : |s n - a| + |t n - b| < ε :=by linarith
  apply lt_of_le_of_lt _ sumClose --!!!W First time using underscore effectively
  apply abs_add_le

--#2
#check lt_div_iff₀
theorem convergesTo_mul_const {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (cs : ConvergesTo s a) : --!!!W Skipping
    ConvergesTo (fun n ↦ c * s n) (c * a) := by
  by_cases h : c = 0 --2
  · convert convergesTo_const 0 --2
    · rw [h]
      ring
    · rw [h]
      ring
  · have acpos : 0 < |c| := abs_pos.mpr h
    intro ε hε
    dsimp
    have εOverAbscPos : ε / |c| > 0 :=sorry
    rcases cs (ε / |c|) εOverAbscPos with ⟨N, hN⟩
    use N; intro n hn
    have h' : |c * s n - c * a| = |c| * |s n - a| := by sorry
    rw [h']
    sorry

--#3
#check sub_le_iff_le_add
#check abs_add_le
theorem exists_abs_le_of_convergesTo {s : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) :
    ∃ N b, ∀ n, N ≤ n → |s n| < b := by
  rcases cs 1 zero_lt_one with ⟨N, h⟩
  use N, |a| + 1
  rintro m hm
  have smCloseToa : |s m - a| < 1 := h m hm
  have smTriangle : |s m| ≤ |s m - a| + |a| := by
    calc --!!!W The later haves could probably be combined in this calc, but the chaining requirement makes working in calc hard
    |s m| = |s m - a + a| := by rw [sub_add_cancel]
    _ ≤ |s m - a| + |a| := abs_add_le (s m - a) (a)
  have smTriangle2 : |s m| - |a| ≤ |s m - a| :=by linarith
  have smTriangle3 : |s m| - |a| < 1 := lt_of_le_of_lt smTriangle2 smCloseToa
  linarith

--#4
#check mul_lt_mul_of_pos_left --!!!W All these theorems have the same name!
#check mul_lt_mul_of_nonneg
#check le_max_left
#check mul_lt_mul''
theorem aux {s t : ℕ → ℝ} {a : ℝ} (cs : ConvergesTo s a) (ct : ConvergesTo t 0) :
    ConvergesTo (fun n ↦ s n * t n) 0 := by
  intro ε εpos
  dsimp
  rcases exists_abs_le_of_convergesTo cs with ⟨N₀, B, h₀⟩
  have Bpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (h₀ N₀ (le_refl _))
  have pos₀ : ε / B > 0 := div_pos εpos Bpos
  rcases ct _ pos₀ with ⟨N₁, h₁⟩ --I replaced _ with (ε / B) because that wasn't obvious to me
  simp at h₁
  let M := max N₀ N₁
  use M; intro m hm
  have mBiggerN0 : m ≥ N₀ := by
    apply le_trans _ hm
    apply le_max_left
  have mBiggerN1 : m ≥ N₁ := by
    apply le_trans _ hm
    apply le_max_right
  have smSmall : |s m| < B := h₀ m mBiggerN0
  have tmSmall : |t m| < ε / B := h₁ m mBiggerN1
  rw [sub_zero]

  rcases lt_trichotomy |s m| 0 with h | h | h --3
  · have smNonneg : |s m| ≥ 0 := abs_nonneg (s m)
    linarith
  · rw [abs_mul, h, zero_mul]; exact εpos
  · calc
    |s m * t m| = |s m| * |t m| := by rw [abs_mul]
    _ ≤ B * |t m| := by
      apply mul_le_mul_of_nonneg_right --2
      · apply le_of_lt smSmall
      · apply abs_nonneg
    _ < B * (ε / B) := by
      apply mul_lt_mul_of_pos_left --2
      · exact tmSmall
      · exact Bpos
    _ = ε := by
      apply mul_div_cancel₀
      linarith
--!!!W Boy Lean is kind of tedious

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

--#5
theorem convergesTo_unique {s : ℕ → ℝ} {a b : ℝ}
      (sa : ConvergesTo s a) (sb : ConvergesTo s b) :
    a = b := by
  by_contra abne
  have : |a - b| > 0 := by
    apply abs_pos.mpr
    intro h
    apply abne
    linarith
  let ε := |a - b| / 2
  have εpos : ε > 0 := by
    change |a - b| / 2 > 0
    linarith
  rcases sa ε εpos with ⟨Na, hNa⟩
  rcases sb ε εpos with ⟨Nb, hNb⟩
  let N := max Na Nb
  have absa : |s N - a| < ε := by
    apply hNa N _
    apply le_max_left
  have absb : |s N - b| < ε := by
    apply hNb N _
    apply le_max_right
  have : |a - b| < |a - b| := by
    have : a - s N + s N = a := sub_add_cancel a (s N)
    nth_rw 1 [← this]
    have : a - s N + s N - b = a - s N + (s N - b) :=by
      rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
    rw [this]
    apply lt_of_le_of_lt (abs_add_le (a - s N) (s N - b)) _
    rw [abs_sub_comm a (s N) ]
    have : |a - b| = ε + ε := by
      unfold ε --!!!W Taken from Leo's solution. I always forget about unfold and always try rw [ε]
      linarith
    rw [this]
    have : |s N - a| + |s N - b| < ε + ε :=by linarith
    exact this
  exact lt_irrefl _ this

section
variable {α : Type*} [LinearOrder α]

def ConvergesTo' (s : α → ℝ) (a : ℝ) :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

end
