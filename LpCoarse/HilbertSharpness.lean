module
public import LpCoarse.HilbertSum

/-! Sharpness for the usual q-sum with a Hilbert space. -/

@[expose] public section
noncomputable section

namespace LpCoarse
open MeasureTheory TopologicalSpace
open scoped ENNReal

variable (H : Type*) [NormedAddCommGroup H]

def firstComponent (q : ℝ≥0∞) (x : SeqSpace q) : WithLp q (SeqSpace q × H) :=
  WithLp.toLp q (x,0)

theorem firstComponent_isometry (q : ℝ≥0∞) [hq : Fact (1 ≤ q)] [hf : Fact (q ≠ ∞)] :
    Isometry (firstComponent H q) := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le hq.out).ne' hf.out
  apply Isometry.of_dist_eq
  intro x y
  rw [WithLp.prod_dist_eq_add hp]
  change (dist x y ^ q.toReal + dist (0:H) 0 ^ q.toReal) ^ (1 / q.toReal) = _
  rw [dist_self,Real.zero_rpow hp.ne',add_zero,one_div,Real.rpow_rpow_inv dist_nonneg hp.ne']

theorem hilbert_sharpness (X : Type*) [MetricSpace X] [Nonempty X]
    [SeparableSpace X] [PreconnectedSpace X]
    (hs : ∀ t : ℝ, 0 < t → ∃ x y : X, dist x y = t)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : X → WithLp q (SeqSpace q × H), 0 < oscillation F ∧ oscillation F ≠ ∞ ∧
      kappa F = oscillation F ∧ kappaExact F = oscillation F := by
  obtain ⟨F,hk,he,ho⟩ := sharpness X hs q
  refine ⟨firstComponent H q ∘ F,?_⟩
  have h : 0 < oscillation F ∧ oscillation F ≠ ∞ ∧
      kappa F = oscillation F ∧ kappaExact F = oscillation F := by
    rw [ho,hk,he]
    exact ⟨ENNReal.ofReal_pos.mpr (spacing_pos q),ENNReal.ofReal_ne_top,rfl,rfl⟩
  simpa only [oscillation,small,kappa,kappaExact,compression,sphere,Function.comp_apply,
    (firstComponent_isometry H q).edist_eq] using h

theorem mixed_hilbert_sharpness (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] [Fact (p ≠ ∞)]
    [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : Mixed p → WithLp q (SeqSpace q × H), 0 < oscillation F ∧ oscillation F ≠ ∞ ∧
      kappa F = oscillation F ∧ kappaExact F = oscillation F := by
  have : SeparableSpace (Mixed p) := (mixedLinearIsometry p).isometry.isEmbedding.separableSpace
  apply hilbert_sharpness
  intro t ht
  let y : SeqSpace 2 := lp.single (E := fun _ : ℕ => ℝ) 2 0 t
  let x : Mixed p := lp.single (E := fun _ : ℕ => SeqSpace 2) p 0 y
  refine ⟨x,0,?_⟩
  rw [dist_zero_right]
  unfold x y
  rw [lp.norm_single (zero_lt_one.trans_le hp.out),lp.norm_single (by norm_num),
    Real.norm_eq_abs,abs_of_pos ht]

theorem unitLp_hilbert_sharpness (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] [hf : Fact (p ≠ ∞)]
    [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : UnitLp p → WithLp q (SeqSpace q × H), 0 < oscillation F ∧ oscillation F ≠ ∞ ∧
      kappa F = oscillation F ∧ kappaExact F = oscillation F := by
  apply hilbert_sharpness
  intro t ht
  refine ⟨Lp.const p _ t,0,?_⟩
  rw [dist_zero_right,Lp.norm_const' _ _ _ (zero_lt_one.trans_le hp.out).ne' hf.out]
  simp [Measure.real,Real.volume_Icc,abs_of_pos ht]

end LpCoarse
