module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
A finite Walsh comparison for Wentao Li's sign-array test.

Use unnormalised sums throughout. A Boolean coordinate records a sign,
with true denoting negation. No positivity is assumed of the quadratic form.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset
abbrev Cube (I : Type) := I → Bool

variable {I : Type}

def flip (x z : Cube I) : Cube I := fun i => x i ^^ z i

def shift (z : Cube I) : Equiv.Perm (Cube I) where
  toFun x := flip x z
  invFun x := flip x z
  left_inv x := by ext i; simp [flip]
  right_inv x := by ext i; simp [flip]

def sign (s x : Bool) : ℝ := if s && x then -1 else 1

variable [Fintype I]

def χ (s x : Cube I) : ℝ := ∏ i, sign (s i) (x i)

theorem χ_flip (s x z : Cube I) : χ s (flip x z) = χ s x * χ s z := by
  unfold χ flip
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases s i <;> cases x i <;> cases z i <;> norm_num [sign]

theorem χ_abs (s x : Cube I) : |χ s x| = 1 := by
  rw [χ, abs_prod]
  apply prod_eq_one
  intro i _
  cases s i <;> cases x i <;> norm_num [sign]

theorem χ_sq (s x : Cube I) : χ s x ^ 2 = 1 := by
  rw [← sq_abs, χ_abs, one_pow]

variable [DecidableEq I]

theorem orthogonal (x y : Cube I) :
    ∑ s : Cube I, χ s x * χ s y =
      if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  split
  next h =>
    subst y
    simp [← pow_two, χ_sq]
  next h =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp_rw [χ, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : I => Bool)
      (fun i s => sign s (x i) * sign s (y i))]
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> norm_num [sign, Fintype.sum_bool] <;>
      exact (hi (hx.trans hy.symm)).elim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def coeff (V : Cube I → H) (s : Cube I) : H := ∑ x, χ s x • V x

theorem parseval (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (V : Cube I → H) :
    ∑ s, B (coeff V s) (coeff V s) =
      (Fintype.card (Cube I) : ℝ) * ∑ x, B (V x) (V x) := by
  simp only [coeff, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← sum_mul, orthogonal]
  simp [ite_mul]

def diff (V : Cube I → H) (z x : Cube I) : H := V (flip x z) - V x

theorem coeff_diff (V : Cube I → H) (s z : Cube I) :
    coeff (diff V z) s = (χ s z - 1) • coeff V s := by
  simp only [coeff, diff, smul_sub, sum_sub_distrib, sub_smul, one_smul, Finset.smul_sum]
  congr 1
  rw [← Equiv.sum_comp (shift z) (fun x => χ s x • V (flip x z))]
  apply sum_congr rfl
  intro x _
  change χ s (flip x z) • V (flip (flip x z) z) = _
  have hx : flip (flip x z) z = x := (shift z).left_inv x
  rw [hx, χ_flip, mul_comm, mul_smul]

def energy (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (V : Cube I → H) (z : Cube I) : ℝ :=
  ∑ x, B (diff V z x) (diff V z x)

theorem spectral (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (V : Cube I → H) (z : Cube I) :
    (Fintype.card (Cube I) : ℝ) * energy B V z =
      ∑ s, 2 * (1 - χ s z) * B (coeff V s) (coeff V s) := by
  rw [energy, ← parseval]
  apply sum_congr rfl
  intro s _
  rw [coeff_diff, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  linear_combination B (coeff V s) (coeff V s) * χ_sq s z

variable {D Ω : Type} [Fintype D] [Fintype Ω]

/-- Unnormalised Fourier multiplier of the random sign change. -/
def weight (z : Ω → Cube I) (s : Cube I) : ℝ := ∑ w, χ s (z w)

def penalty (e : D → Cube I) (s : Cube I) : ℝ := ∑ a, (1 - χ s (e a))

omit [DecidableEq I] in
theorem penalty_nonneg (e : D → Cube I) (s : Cube I) : 0 ≤ penalty e s := by
  apply sum_nonneg
  intro a _
  exact sub_nonneg.mpr ((le_abs_self _).trans_eq (χ_abs s _))

theorem energy_sum (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (V : Cube I → H) (z : Ω → Cube I) :
    (Fintype.card (Cube I) : ℝ) * (∑ w, energy B V (z w)) =
      ∑ s, 2 * (Fintype.card Ω - weight z s) * B (coeff V s) (coeff V s) := by
  rw [mul_sum]
  simp_rw [spectral]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_mul, ← mul_sum, sum_sub_distrib]
  simp [weight]

theorem comparison_sum (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (V : Cube I → H)
    (z : Ω → Cube I) (e : D → Cube I) :
    (Fintype.card (Cube I) : ℝ) *
        (∑ a, ∑ w, (energy B V (flip (z w) (e a)) - energy B V (z w))) =
      ∑ s, 2 * (weight z s * penalty e s) * B (coeff V s) (coeff V s) := by
  rw [mul_sum]
  simp_rw [sum_sub_distrib, mul_sub, energy_sum B V z,
    energy_sum B V (fun w => flip (z w) (e _)), ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  unfold penalty
  rw [mul_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  simp_rw [weight, χ_flip, ← sum_mul]
  ring

/-- Walsh comparison for arbitrary sign changes satisfying the scalar multiplier estimate. -/
theorem walsh (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (K : ℝ)
    (hB : ∀ v, |B v v| ≤ K * ‖v‖ ^ 2)
    (V : Cube I → H) (z : Ω → Cube I) (e : D → Cube I) (C : ℝ)
    (hdamp : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card Ω - weight z s)) :
    |∑ a, ∑ w, (energy B V (flip (z w) (e a)) - energy B V (z w))| ≤
      C * K * (∑ w, ∑ x, ‖diff V (z w) x‖ ^ 2) := by
  have he : ∀ w, ∑ x, ‖diff V (z w) x‖ ^ 2 = energy (innerₗ H) V (z w) := by
    intro w
    simp [energy]
  have hc : 0 < (Fintype.card (Cube I) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, comparison_sum, mul_left_comm]
  simp_rw [he, energy_sum]
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro s _
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (penalty_nonneg e s)]
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  have ht := mul_le_mul (hdamp s) (hB (coeff V s)) (abs_nonneg _)
    ((mul_nonneg (abs_nonneg _) (penalty_nonneg e s)).trans (hdamp s))
  linarith only [ht]

end LpCoarse
