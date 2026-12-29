module

public import LpCoarse.IntegralWalsh
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The real and imaginary parts of the exponential represent the qth
power of distance for 0 < q < 2. We integrate squared differences on
the positive half-axis, with an explicit normalization by the unit cost. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Fn
open MeasureTheory Set Real

def chord (t : ℝ) := 2 * (1 - cos t)
def density (q t : ℝ) := |t| ^ (-1-q)
def unitCost (q t : ℝ) := density q t * chord t
def normalizer (q : ℝ) := ∫ t in Ioi (0:ℝ), unitCost q t

theorem chord_bounds (t : ℝ) : 0 ≤ chord t ∧ chord t ≤ 4 ∧ chord t ≤ t^2 := by
  refine ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _)),?_,?_⟩
  · unfold chord
    linarith [neg_one_le_cos t]
  · have he : chord t = 4 * sin (t/2)^2 := by
      rw [chord,show cos t = 2 * cos (t/2)^2 - 1 by
        simpa only [show 2 * (t / 2) = t by ring] using cos_two_mul (t/2),sin_sq]
      ring
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x:=t/2)) 2
    rw [sq_abs,sq_abs] at hh
    linarith

lemma unitCost_pos {q t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : 0 < unitCost q t := by
  have hp := ht.1
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl (ht.2.trans (by linarith [pi_gt_three])) hp
  rw [cos_zero] at hc
  exact mul_pos (by unfold density; positivity) (mul_pos (by norm_num) (sub_pos.mpr hc))

theorem unitCost_int {q : ℝ} (hq : 0 < q) (hq' : q < 2) :
    IntegrableOn (unitCost q) (Ioi 0) volume := by
  have hm : Measurable (unitCost q) := by unfold unitCost density chord; fun_prop
  have hn (t : ℝ) : ‖unitCost q t‖ = density q t * chord t := by
    rw [Real.norm_eq_abs,unitCost,abs_of_nonneg]
    exact mul_nonneg (by unfold density; positivity) (chord_bounds t).1
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have ha : IntegrableOn (fun t : ℝ => t^(1-q)) (Ioc 0 1) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
    apply Integrable.mono' ha hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hn]
    apply (mul_le_mul_of_nonneg_left (chord_bounds t).2.2
      (by unfold density; positivity : 0 ≤ density q t)).trans_eq
    rw [density,abs_of_pos ht.1,← Real.rpow_two,← Real.rpow_add ht.1,
      show -1-q+2 = 1-q by ring]
  · have ha := (integrableOn_Ioi_rpow_of_lt (by linarith : -1-q < -1)
      (zero_lt_one : (0:ℝ) < 1)).mul_const (4:ℝ)
    apply Integrable.mono' ha hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hn,density,abs_of_pos (zero_lt_one.trans ht)]
    exact mul_le_mul_of_nonneg_left (chord_bounds t).2.1 (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

theorem normalizer_pos {q : ℝ} (hq : 0 < q) (hq' : q < 2) : 0 < normalizer q := by
  have hn : 0 ≤ unitCost q := fun t =>
    mul_nonneg (by unfold density; positivity) (chord_bounds t).1
  apply (integral_pos_iff_support_of_nonneg hn (unitCost_int hq hq')).mpr
  apply lt_of_lt_of_le _ (measure_mono (show Ioc (0:ℝ) 1 ⊆ Function.support (unitCost q)
    from fun _ ht => (unitCost_pos ht).ne'))
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ ht => ht.1)]
  simp

lemma dilate {q r : ℝ} (hq : 0 < q) (hq' : q < 2) (hr : 0 ≤ r) :
    Has (volume.restrict (Ioi (0:ℝ))) (fun t => density q t * chord (r*t))
      (normalizer q * r^q) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [Has,chord,Real.zero_rpow hq.ne']
  have he : (fun t => density q t * chord (r*t)) =
      (fun t => r^(q+1) * unitCost q (r*t)) := by
    funext t
    rw [unitCost,density,density,abs_mul,abs_of_pos h,
      Real.mul_rpow h.le (abs_nonneg _),← mul_assoc,← mul_assoc,
      ← Real.rpow_add h,show q + 1 + (-1-q) = 0 by ring,Real.rpow_zero,one_mul]
  rw [he]
  have hi := (integrableOn_Ioi_comp_mul_left_iff (unitCost q) 0 h).mpr
    (by simpa using unitCost_int hq hq')
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_comp_mul_left_Ioi (unitCost q) 0 h,mul_zero,smul_eq_mul,
    Real.rpow_add h,Real.rpow_one,normalizer]
  field_simp

theorem chord_cost {q : ℝ} (hq : 0 < q) (hq' : q < 2) (x y : ℝ) :
    Has (volume.restrict (Ioi (0:ℝ))) (fun t => density q t / normalizer q * chord ((x-y)*t))
      (dist x y ^ q) := by
  have he (t : ℝ) : chord ((x-y)*t) = chord (|x-y| * t) := by
    unfold chord
    rcases le_total 0 (x-y) with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,neg_mul,cos_neg]
  simp_rw [he,div_eq_inv_mul, mul_assoc,Real.dist_eq]
  have h := (dilate hq hq' (abs_nonneg (x-y))).mul (normalizer q)⁻¹
  rwa [inv_mul_cancel_left₀ (normalizer_pos hq hq').ne'] at h

end LpCoarse.Fn
