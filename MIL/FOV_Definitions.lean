module
-- import Mathlib
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

variable {X : Type*} [Fintype X] [Nonempty X]

--value functions are those from X to ℝ

open Filter Topology

--Set of F-proxies for a given set X, value func f, and threshold b
def Fproxies (f : X → ℝ) (b : ℝ) : Set (X → ℝ) :=
  {g | (∑ x : X, (if (f x ≠ g x) then (1 : ℝ) else (0:ℝ))) / Fintype.card X ≤ b}

--all functions are proxies to themselves for all sets X and all thresholds b
theorem proxy_to_self (f : X → ℝ) (b : ℝ)
  (zero_le_f : ∀ x, 0 ≤ f x) (f_le_one : ∀ x, f x ≤ 1)
  (zero_le_b : 0 ≤ b) (b_le_one : b ≤ 1):
  f ∈ Fproxies f b := by
  --as an exercise, I went through this proof, but just doing simp compiles it
  unfold Fproxies; rw [Set.mem_ofPred_eq]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  have sum_eq_zero : (∑ x, if f x ≠ f x then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply ite_eq_right
    intro hf
    exact hf rfl
  rw [sum_eq_zero]
  apply mul_nonneg --2
  · assumption
  · exact Nat.cast_nonneg (Fintype.card X)

--specific example with concrete functions
noncomputable def f : Fin 3 → ℝ := ![0, 1, 1]
noncomputable def g : Fin 3 → ℝ := ![0, 1, 0]
example : g ∈ Fproxies f 0.5 := by
  unfold Fproxies; simp
  apply (div_le_iff₀ _).mpr --2
  · rw [Fin.sum_univ_three]
    simp [f, g]
    norm_num
  · norm_num

--!!! Need g to be measurable in general, but all funcs are measurable on finite X
def Optimizers
  (g : X → ℝ) --(zero_le_g : ∀ x, 0 ≤ g x) (g_le_one : ∀ x, g x ≤ 1)
  (p : Convexity.StdSimplex ℝ X) :
  Set (ℝ → Convexity.StdSimplex ℝ X) := {Ω |
  (Ω 0 = p) ∧
  (∀ a b : ℝ, a < b → ∑ x, (Ω a).1 x * g x ≤ ∑ x, (Ω b).1 x * g x) ∧
  (Tendsto (fun k : ℝ => ∑ x, (Ω k).1 x * g x) atTop
    (𝓝 (Finset.univ.sup' Finset.univ_nonempty g)))}


--Specific optimizer example
noncomputable def p : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![1/5, 3/10, 1/2]
  nonneg := by
    intro i
    fin_cases i <;> simp; norm_num
  total := by
    rw [Finsupp.sum_fintype] --2
    · simp [Fin.sum_univ_three]
      norm_num
    · intro i
      rfl
noncomputable def pConc : Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![0, 1, 0]
  nonneg := by
    intro i
    fin_cases i <;> simp
  total := by
    rw [Finsupp.sum_fintype] --2
    · simp [Fin.sum_univ_three]
    · intro i
      rfl
-- noncomputable def g : Fin 3 → ℝ := ![0, 1, 0]
noncomputable def Ω (k : ℝ) : Convexity.StdSimplex ℝ (Fin 3) :=
  if k ≤ 0 then p else pConc
  --Ω is an immediate optimizer
example : Ω ∈ (Optimizers g p) := by
  unfold Optimizers; rw [Set.mem_ofPred_eq]; refine ⟨?_, ?_, ?_⟩ --3 (the three properties of optimizer)
  · unfold Ω
    rw [ite_eq_left le_rfl]
  · intro a b a_lt_b --(arbitrary real values)
    unfold Ω
    rcases le_or_gt a 0 with a_le_zero | zero_lt_a --2 (either Ω a is p or pConc)
    · rw [ite_eq_left a_le_zero]
      rcases le_or_gt b 0 with b_le_zero | zero_lt_b --2 (either Ω b is p or pConc)
      · rw [ite_eq_left b_le_zero]
      · rw [ite_eq_right (not_le.mpr zero_lt_b)]
        simp [Fin.sum_univ_three, g, p, pConc]
        norm_num
    · rw [ite_eq_right (not_le.mpr zero_lt_a)]
      have zero_lt_b : 0 < b := lt_trans zero_lt_a a_lt_b
      rw [ite_eq_right (not_le.mpr zero_lt_b)]
  · have expect_g_eventually_one : (∀ᶠ k in atTop, ((fun k : ℝ => ∑ x, (Ω k).1 x * g x) k = 1)) :=by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k zero_lt_k
      rw [Fin.sum_univ_three]
      simp [g, Ω]
      rw [ite_eq_right (not_le.mpr zero_lt_k)] --2
      · simp [pConc]
    have sup_g_eq_one : Finset.univ.sup' Finset.univ_nonempty g = 1 :=by
      apply le_antisymm --2
      · apply Finset.sup'_le --!!!W Important lemma for working with sup
        intro x hx
        fin_cases x <;> simp [g] --!!!W I don't really understand how this line works
      · have g_one_eq_one : g 1 = 1 := by simp [g]
        rw [← g_one_eq_one]
        exact Finset.le_sup' g (Finset.mem_univ 1) --
    rw [sup_g_eq_one]
    exact tendsto_nhds_of_eventually_eq expect_g_eventually_one

#check Finset.le_sup'
#check Finset.mem_univ
#check tendsto_nhds_of_eventually_eq
#check Tendsto.congr'
#check tendsto_const_nhds
#check not_le
#check le_rfl
#check Finsupp.sum_fintype
#check div_le_iff₀
#check Finset.sum_eq_zero
#check if_neg

#min_imports
