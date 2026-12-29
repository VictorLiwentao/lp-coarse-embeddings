module

public import LpCoarse.Geometry
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The Gaussian copy of ℓ₂ in real Lp

The norm computation is on the finitely supported vectors.
Completeness of Lp then gives the map on the whole row space.
-/

@[expose] public section
noncomputable section
namespace LpCoarse.GaussianModel
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

abbrev Path := ℕ → ℝ
abbrev normal := gaussianReal 0 1
abbrev law : Measure Path := Measure.infinitePi fun _ => normal

/-- Summands on the product of standard Gaussian laws. -/
def term (x : ℕ → ℝ) (i : ℕ) (ω : Path) : ℝ := x i * ω i

def square (r : ℝ) : ℝ≥0 := NNReal.mk (r^2) (sq_nonneg _)

lemma term_measurable (x : ℕ → ℝ) (i : ℕ) : Measurable (term x i) :=
  measurable_const.mul (measurable_pi_apply i)

lemma coord_law (i : ℕ) : HasLaw (fun ω : Path => ω i) normal law :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩

lemma term_law (x : ℕ → ℝ) (i : ℕ) :
    HasLaw (term x i) (gaussianReal 0 (square (x i))) law := by
  unfold term square
  simpa only [mul_zero, mul_one] using gaussianReal_const_mul (coord_law i) (x i)

lemma term_indep (x : ℕ → ℝ) : iIndepFun (term x) law :=
  iIndepFun_infinitePi (P := fun _ : ℕ => normal) (X := fun i u => x i * u)
    (fun _ => measurable_const.mul measurable_id)

lemma sum_law (x : ℕ → ℝ) (s : Finset ℕ) :
    HasLaw (∑ i ∈ s, term x i) (gaussianReal 0 (∑ i ∈ s, square (x i))) law := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, gaussianReal_zero_var]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    change law.map (fun _ => (0 : ℝ)) = _
    rw [Measure.map_const, measure_univ, one_smul]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h := ((term_indep x).indepFun_finsetSum_of_notMem (term_measurable x) hi).symm
    refine ⟨(term_law x i).aemeasurable.add ih.aemeasurable, ?_⟩
    simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun h (term_law x i) ih

/-- Embed finite rows by their coordinate values. -/
def includeRow : (ℕ →₀ ℝ) →ₗ[ℝ] SeqSpace 2 := Finsupp.linearCombination ℝ (axis 2)

lemma include_single (i : ℕ) (a : ℝ) :
    includeRow (Finsupp.single i a) = lp.single (E := fun _ : ℕ => ℝ) 2 i a := by
  rw [includeRow, Finsupp.linearCombination_single, axis, ← lp.single_smul]
  simp

lemma dense_includeRow : DenseRange includeRow := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x)
    (Eventually.of_forall fun s => ?_)
  refine ⟨∑ i ∈ s, Finsupp.single i (x i), ?_⟩
  rw [map_sum]
  exact sum_congr rfl fun i _ => include_single _ _

lemma includeRow_norm_sq (x : ℕ →₀ ℝ) :
    ‖includeRow x‖ ^ 2 = ∑ i ∈ x.support, x i ^ 2 := by
  have heq : includeRow x = ∑ i ∈ x.support,
      lp.single (E := fun _ : ℕ => ℝ) 2 i (x i) := by
    rw [includeRow, Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_congr rfl fun i _ => ?_
    rw [axis, ← lp.single_smul]
    simp
  rw [heq]
  simpa using lp.norm_sum_single (p := 2) (E := fun _ : ℕ => ℝ) (by norm_num)
    (fun i => x i) x.support

/-- All finite Gaussian rows have the law of one Gaussian multiplied by
the Euclidean norm of the row. This also covers the zero row. -/
lemma row_identDistrib (x : ℕ →₀ ℝ) :
    IdentDistrib (∑ i ∈ x.support, term x i) (‖includeRow x‖ • (id : ℝ → ℝ)) law normal := by
  refine (sum_law x x.support).identDistrib ⟨(measurable_const.mul measurable_id).aemeasurable, ?_⟩
  change normal.map (fun u => ‖includeRow x‖ * u) = _
  rw [normal, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  rw [NNReal.coe_sum]
  exact includeRow_norm_sq x

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] [hf : Fact (p ≠ ∞)]

def gamma (p : ℝ≥0∞) := (eLpNorm id p normal).toReal

lemma gamma_pos : 0 < gamma p := by
  refine ENNReal.toReal_pos ?_ (memLp_id_gaussianReal' p hf.out).ne
  intro h
  have heq := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp.out).ne').mp h
  have hv := variance_congr heq
  rw [variance_id_gaussianReal, variance_zero] at hv
  norm_num at hv

omit hp in
lemma coord_mem (i : ℕ) : MemLp (fun ω : Path => ω i) p law := by
  have h : IdentDistrib id (fun ω : Path => ω i) normal law :=
    ⟨measurable_id.aemeasurable, (coord_law i).aemeasurable,
      (Measure.map_id).trans (coord_law i).map_eq.symm⟩
  exact h.memLp_snd (memLp_id_gaussianReal' p hf.out)

def coordinate (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] (i : ℕ) : Lp ℝ p law :=
  (coord_mem i).toLp _

def finiteGaussian (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    (ℕ →₀ ℝ) →ₗ[ℝ] Lp ℝ p law :=
  Finsupp.linearCombination ℝ (coordinate p)

lemma finiteGaussian_ae (x : ℕ →₀ ℝ) :
    ⇑(finiteGaussian p x) =ᵐ[law] ∑ i ∈ x.support, term x i := by
  rw [finiteGaussian, Finsupp.linearCombination_apply, Finsupp.sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have heq (i : ℕ) : ⇑(x i • coordinate p i) =ᵐ[law] term x i := by
    refine (Lp.coeFn_smul _ _).trans ?_
    filter_upwards [(coord_mem (p := p) i).coeFn_toLp] with ω hω
    change x i * ((coord_mem (p := p) i).toLp _) ω = x i * ω i
    rw [hω]
  filter_upwards [ae_all_iff.mpr heq] with ω hω
  rw [Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun i _ => hω i

lemma finiteGaussian_norm (x : ℕ →₀ ℝ) :
    ‖finiteGaussian p x‖ = ‖includeRow x‖ * gamma p := by
  rw [Lp.norm_def, eLpNorm_congr_ae (finiteGaussian_ae x), (row_identDistrib x).eLpNorm_eq,
    eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, norm_norm]
  rfl

def normalized (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    (ℕ →₀ ℝ) →ₗ[ℝ] Lp ℝ p law := (gamma p)⁻¹ • finiteGaussian p

lemma normalized_norm (x : ℕ →₀ ℝ) :
    ‖normalized p x‖ = ‖includeRow x‖ := by
  have h := gamma_pos (p := p)
  rw [normalized, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h), finiteGaussian_norm]
  field_simp

/-- A real linear isometry on the full Hilbert row space. -/
def rowIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p ≠ ∞)] :
    SeqSpace 2 →ₗᵢ[ℝ] Lp ℝ p law :=
  (normalized p).extendOfIsometry dense_includeRow normalized_norm

end LpCoarse.GaussianModel
