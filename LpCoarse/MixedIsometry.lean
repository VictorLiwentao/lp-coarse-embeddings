module

public import LpCoarse.GaussianRows
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The isometric copy of ℓp(ℓ₂) in Lp[0,1]

A geometric random variable chooses the row, independently of a sequence
of standard Gaussians. Multiplication by the reciprocal p-th root of the
row probability makes each row contribute its full p-th power. Finally,
realize this joint probability on the unit interval.
-/

@[expose] public section
noncomputable section
namespace LpCoarse
namespace GaussianModel
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

lemma half_ne_zero : half ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  change (1 : ℝ) / 2 = 0 at this
  norm_num at this

lemma half_ne_one : half ≠ 1 := by
  intro h
  have := congrArg Subtype.val h
  change (1 : ℝ) / 2 = 1 at this
  norm_num at this

abbrev source := ℕ × Path
abbrev joint : Measure source := (geometricMeasure half).prod law

def massAt (n : ℕ) : ℝ := (1 - (half : ℝ)) ^ n * half

lemma massAt_pos (n : ℕ) : 0 < massAt n :=
  geometricMeasure_pos half_ne_zero half_ne_one n

def factor (p : ℝ≥0∞) (n : ℕ) : ℝ := (massAt n)⁻¹ ^ p.toReal⁻¹

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hf : Fact (p ≠ ∞)]

lemma p_ne_zero (p : ℝ≥0∞) [h : Fact (1 ≤ p)] : p ≠ 0 := (zero_lt_one.trans_le h.out).ne'

lemma p_positive (p : ℝ≥0∞) [h : Fact (1 ≤ p)] [ht : Fact (p ≠ ∞)] :
    0 < p.toReal := ENNReal.toReal_pos (p_ne_zero p) ht.out

lemma factor_norm_pow (n : ℕ) : ‖factor p n‖ ^ p.toReal = (massAt n)⁻¹ := by
  have h := massAt_pos n
  rw [factor, Real.norm_eq_abs, abs_of_pos (by positivity),
    Real.rpow_inv_rpow (by positivity) (p_positive p).ne']

/-- Joint function obtained by evaluating each Gaussian row on its own fiber. -/
def realization (x : Mixed p) (z : source) : ℝ :=
  factor p z.1 * rowIsometry p (x z.1) z.2

lemma measurable_realization (x : Mixed p) : Measurable (realization x) :=
  measurable_from_prod_countable_right fun n => by
    change Measurable fun ω => factor p n * (rowIsometry p (x n)) ω
    exact measurable_const.mul (Lp.stronglyMeasurable (rowIsometry p (x n))).measurable

lemma row_integral (x : Mixed p) (n : ℕ) :
    ∫ ω, ‖rowIsometry p (x n) ω‖ ^ p.toReal ∂law = ‖x n‖ ^ p.toReal := by
  let f := rowIsometry p (x n)
  have h : ‖f‖ = ‖x n‖ := (rowIsometry p).norm_map _
  rw [← h, Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p_ne_zero p) hf.out (Lp.aestronglyMeasurable f),
    Real.rpow_inv_rpow (by positivity) (p_positive p).ne']

lemma realization_pow (x : Mixed p) (n : ℕ) (ω : Path) :
    ‖realization x (n, ω)‖ ^ p.toReal =
      (massAt n)⁻¹ * ‖rowIsometry p (x n) ω‖ ^ p.toReal := by
  unfold realization
  dsimp only
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), factor_norm_pow]

lemma realization_row_integral (x : Mixed p) (n : ℕ) :
    ∫ ω, ‖realization x (n, ω)‖ ^ p.toReal ∂law =
      (massAt n)⁻¹ * ‖x n‖ ^ p.toReal := by
  simp_rw [realization_pow x n, integral_const_mul, row_integral]

lemma realization_row_integrable (x : Mixed p) (n : ℕ) :
    Integrable (fun ω => ‖realization x (n, ω)‖ ^ p.toReal) law := by
  simp_rw [realization_pow]
  exact ((Lp.memLp (rowIsometry p (x n))).integrable_norm_rpow (p_ne_zero p) hf.out).const_mul _

lemma weighted_integrable (x : Mixed p) :
    Integrable (fun n => (massAt n)⁻¹ * ‖x n‖ ^ p.toReal) (geometricMeasure half) := by
  rw [integrable_geometricMeasure_iff half_ne_zero]
  refine (lp.hasSum_norm (p_positive p) x).summable.congr fun n => ?_
  have h := massAt_pos n
  change _ = massAt n * ‖(massAt n)⁻¹ * ‖x n‖ ^ p.toReal‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ h.ne',
    one_mul]

lemma realization_integrable (x : Mixed p) :
    Integrable (fun z => ‖realization x z‖ ^ p.toReal) joint := by
  refine (integrable_prod_iff (by have := measurable_realization x; fun_prop)).mpr
    ⟨Eventually.of_forall (realization_row_integrable x), ?_⟩
  have h : ∀ n ω, ‖‖realization x (n, ω)‖ ^ p.toReal‖ =
      ‖realization x (n, ω)‖ ^ p.toReal :=
    fun n ω => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp_rw [h, realization_row_integral]
  exact weighted_integrable x

lemma realization_memLp (x : Mixed p) : MemLp (realization x) p joint := by
  refine (memLp_norm_rpow_iff (measurable_realization x).aestronglyMeasurable
    (p_ne_zero p) hf.out).mp ?_
  rw [div_eq_mul_inv, ENNReal.mul_inv_cancel (p_ne_zero p) hf.out, memLp_one_iff_integrable]
  exact realization_integrable x

lemma realization_integral (x : Mixed p) :
    ∫ z, ‖realization x z‖ ^ p.toReal ∂joint = ‖x‖ ^ p.toReal := by
  rw [integral_prod _ (realization_integrable x), integral_geometricMeasure half_ne_zero,
    lp.norm_rpow_eq_tsum (p_positive p) x]
  refine tsum_congr fun n => ?_
  rw [realization_row_integral, smul_eq_mul]
  change massAt n * ((massAt n)⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ (massAt_pos n).ne', one_mul]

lemma realization_norm (x : Mixed p) : ‖(realization_memLp x).toLp _‖ = ‖x‖ := by
  rw [Lp.norm_toLp, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p_ne_zero p) hf.out
      (measurable_realization x).aestronglyMeasurable,
    realization_integral, Real.rpow_rpow_inv (norm_nonneg _) (p_positive p).ne']

lemma realization_add (x y : Mixed p) :
    realization (x+y) =ᵐ[joint] realization x + realization y := by
  have ha (n : ℕ) := Lp.coeFn_add (rowIsometry p (x n)) (rowIsometry p (y n))
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := geometricMeasure half)).ae
    (ae_all_iff.mpr ha)] with z hz
  have hz' := hz z.1
  simp only [realization, lp.coeFn_add, Pi.add_apply, map_add, hz', mul_add]

lemma realization_smul (c : ℝ) (x : Mixed p) :
    realization (c • x) =ᵐ[joint] c • realization x := by
  have ha (n : ℕ) := Lp.coeFn_smul c (rowIsometry p (x n))
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := geometricMeasure half)).ae
    (ae_all_iff.mpr ha)] with z hz
  have hz' := hz z.1
  simp only [realization, lp.coeFn_smul, Pi.smul_apply, map_smul, hz', smul_eq_mul]
  ring

/-- Assemble all rows, respecting the vector-space operations modulo
almost-everywhere equality. -/
def jointIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    Mixed p →ₗᵢ[ℝ] Lp ℝ p joint where
  toFun x := (realization_memLp x).toLp _
  map_add' x y := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (realization_add x y)
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (realization_smul c x)
  norm_map' := realization_norm

/-- Relate the probability space on the unit interval subtype to the
restriction of Lebesgue measure used by `UnitLp`. -/
lemma project_preserves :
    MeasurePreserving (Set.projIcc (0 : ℝ) 1 zero_le_one)
      (volume.restrict (Set.Icc 0 1)) volume := by
  refine ⟨continuous_projIcc.measurable, ?_⟩
  have h : (Set.projIcc (0 : ℝ) 1 zero_le_one) ∘
      (Subtype.val : unitInterval → ℝ) = id := by
    funext x
    exact Set.projIcc_of_mem zero_le_one x.property
  rw [← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map continuous_projIcc.measurable measurable_subtype_coe, h, Measure.map_id]

theorem exists_source :
    ∃ f : ℝ → source, MeasurePreserving f (volume.restrict (Set.Icc 0 1)) joint := by
  obtain ⟨f, hm, he⟩ := joint.exists_measurable_map_eq
  have h : MeasurePreserving f volume joint := ⟨hm, he⟩
  exact ⟨_, h.comp project_preserves⟩

end GaussianModel

open MeasureTheory
open scoped ENNReal

/-- The real linear isometry used in Section 1. It works for every finite
exponent at least one. -/
def mixedLinearIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    Mixed p →ₗᵢ[ℝ] UnitLp p :=
  (Lp.compMeasurePreservingₗᵢ ℝ GaussianModel.exists_source.choose
    GaussianModel.exists_source.choose_spec).comp (GaussianModel.jointIsometry p)

/-- The isometry in the exponent convention of the obstruction theorem. -/
theorem mixed_isometry {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    ∃ ι : Mixed p → UnitLp p, Isometry ι := by
  have : Fact (p ≠ ∞) := ⟨by intro h; norm_num [h] at hp⟩
  exact ⟨mixedLinearIsometry p, (mixedLinearIsometry p).isometry⟩

end LpCoarse
