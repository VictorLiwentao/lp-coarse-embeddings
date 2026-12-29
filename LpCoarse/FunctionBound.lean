module

public import LpCoarse.FourierCost
public import LpCoarse.FunctionObstruction

/-! Comparison below and at two by the ordinary positive quadratic form.
Together with the signed estimate above two this proves both source
versions of the function-space inequality for every 1 ≤ q < p. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Fn
open Finset MeasureTheory Set Real
open scoped ENNReal

variable {D I W : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
    {z : W → Cube I} {e : D → Cube I} {C : ℝ}
    {P Q : Cube I → Cube I → ℝ}

theorem chord_eq (x y t : ℝ) :
    chord ((x-y)*t) =
      ‖cos (x*t) - cos (y*t)‖ ^ 2 + ‖sin (x*t) - sin (y*t)‖ ^ 2 := by
  rw [chord,sub_mul,cos_sub,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith only [sin_sq_add_cos_sq (x*t),sin_sq_add_cos_sq (y*t)]

lemma plus (hp : Inequality z e 1 1 C 0 P (fun _ => 0))
    (hq : Inequality z e 1 1 C 0 Q (fun _ => 0)) :
    Inequality z e 1 1 C 0 (fun i j => P i j + Q i j) (fun _ => 0) := by
  simp only [Inequality,one_mul,zero_mul,add_zero,mul_add,sum_add_distrib,sum_sub_distrib] at *
  linarith

lemma scale {a : ℝ} (ha : 0 ≤ a) (hp : Inequality z e 1 1 C 0 P (fun _ => 0)) :
    Inequality z e 1 1 C 0 (fun i j => a * P i j) (fun _ => 0) := by
  unfold Inequality at hp ⊢
  have hh := mul_le_mul_of_nonneg_left hp ha
  simp only [one_mul,zero_mul,add_zero,mul_sum,mul_sub,mul_left_comm C a] at hh ⊢
  exact hh

theorem walsh_low {q : ℝ} (hq : 0 < q) (hq' : q < 2)
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    (f : Cube I → ℝ) :
    Inequality z e 1 1 C 0 (fun i j => dist (f i) (f j) ^ q) (fun _ => 0) := by
  refine integrate (P := fun t i j => density q t / normalizer q * chord ((f i-f j)*t))
    (u := fun (_ : ℝ) (_ : Cube I) => 0) ?_ (fun i j => chord_cost hq hq' (f i) (f j))
      (fun _ => by simp [Has])
  intro t
  apply scale (div_nonneg (by unfold density; positivity) (normalizer_pos hq hq').le)
  simp_rw [chord_eq]
  exact plus (walsh_norm hd (fun i => cos (f i*t))) (walsh_norm hd (fun i => sin (f i*t)))

theorem scalar_low {q : ℝ} (hq : 0 < q) (hq' : q ≤ 2) : ScalarBound q 2 := by
  intro ε hε
  refine ⟨1,one_pos,?_⟩
  intro D I W _ _ _ _ z e C R hC hR hd f y
  have hh : Inequality z e 1 1 C 0 (fun i j => dist (f i) (f j) ^ q) (fun _ => 0) := by
    rcases hq'.eq_or_lt with h|h
    · subst q
      simp_rw [Real.rpow_two,dist_eq_norm]
      exact walsh_norm hd f
    · exact walsh_low hq h hd f
  simp only [sub_self,Real.rpow_zero,mul_one]
  unfold Inequality at hh ⊢
  refine le_trans ?_ (hh.trans ?_)
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro w _
    apply sum_le_sum
    intro g _
    apply sub_le_sub
    · exact mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (by positivity)
  · apply sum_le_sum
    intro w _
    apply sum_le_sum
    intro g _
    rw [zero_mul]
    exact add_le_add le_rfl (by positivity)

end LpCoarse.Fn

namespace LpCoarse
open scoped ENNReal
variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [hq1 : Fact (1 ≤ q)] [hqf : Fact (q ≠ ∞)]

/-- Theorem B(ii), mixed sequence source. -/
theorem mixed_function_bound (hp : 2 < p.toReal) (hgap : q.toReal < p.toReal)
    (F : Mixed p → UnitLp q) : kappaExact F ≤ oscillation F := by
  rcases le_or_gt q.toReal 2 with h|h
  · exact Fn.mixed_of_scalar hp h hp
      (Fn.scalar_low (ENNReal.toReal_pos (zero_lt_one.trans_le hq1.out).ne' hqf.out) h) F
  · exact Fn.mixed_of_scalar hp le_rfl hgap (Fn.scalar_high h) F

/-- Theorem B(ii), unit interval source. -/
theorem unitLp_function_bound (hp : 2 < p.toReal) (hgap : q.toReal < p.toReal)
    (F : UnitLp p → UnitLp q) :
    kappaExact F ≤ oscillation F ∧ ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  obtain ⟨ι,hi⟩ := mixed_isometry hp
  have h := transfer hi F (mixed_function_bound hp hgap (F ∘ ι))
  exact ⟨h,no_coarse h,no_uniform h⟩

end LpCoarse
