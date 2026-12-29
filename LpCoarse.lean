module

public import LpCoarse.CenterConstruction
public import LpCoarse.SignedApproximation
public import LpCoarse.MixedIsometry
public import LpCoarse.FunctionSharpness
public import LpCoarse.DirectHilbert
public import LpCoarse.HilbertSharpness

/-!
Theorems A, B and C of Wentao Li's *A sharp obstruction to coarse embeddings of
Lp into ℓp above two*.
See LEAN.md for the scope of each result.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The diagonal result on the mixed sequence space, given precisely
the signed approximation and the prefix-center estimates. -/
theorem mixed_of_estimates (hp : 2 < p.toReal) (F : Mixed p → SeqSpace p)
    (ha : SignedApproximation (SeqSpace p) p.toReal)
    (hb : CenterEstimates F) :
    kappaExact F ≤ oscillation F ∧ ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F :=
  diagonal_of_estimates F hp ha (tests_of_blocks (by linarith) (blocks_of_centers (by linarith) hb))

/-- Theorem A reduced to the two preceding analytic inputs and an isometry
of the mixed sequence space into real Lp on the unit interval. -/
theorem unitLp_of_estimates (hp : 2 < p.toReal) (F : UnitLp p → SeqSpace p)
    (ι : Mixed p → UnitLp p) (hi : Isometry ι)
    (ha : SignedApproximation (SeqSpace p) p.toReal)
    (hb : CenterEstimates (F ∘ ι)) :
    (∀ t : ℝ, 0 < t → sphere F t ≤ oscillation F) ∧
      ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  have he := transfer hi F (mixed_of_estimates hp (F ∘ ι) ha hb).1
  exact ⟨fun t ht => (le_iSup_of_le t <| le_iSup (fun _ : 0 < t => sphere F t) ht).trans he,
    no_coarse he,no_uniform he⟩

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The sequence-space case of Theorem B on the mixed source. -/
theorem mixed_sequence_bound (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hgap : 4 - 4/q.toReal < p.toReal) (F : Mixed p → SeqSpace q) :
    kappaExact F ≤ oscillation F :=
  obstruction_of_estimates F hq hgap (sequence_signed hq)
    (tests_of_blocks (by linarith) (blockEstimate (by linarith) (by linarith) F))

/-- The same inequality on the full function space, including both
nonembedding conclusions. There is no regularity assumption on F. -/
theorem unitLp_sequence_bound (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hgap : 4 - 4/q.toReal < p.toReal) (F : UnitLp p → SeqSpace q) :
    kappaExact F ≤ oscillation F ∧ ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  obtain ⟨ι, hi⟩ := mixed_isometry hp
  have h := transfer hi F (mixed_sequence_bound hp hq hgap (F ∘ ι))
  exact ⟨h, no_coarse h, no_uniform h⟩

/-- Theorem A, including an attainable positive sharpness witness. -/
theorem theoremA (hp : 2 < p.toReal) :
    (∀ F : UnitLp p → SeqSpace p,
      (∀ t : ℝ, 0 < t → sphere F t ≤ oscillation F) ∧
        ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F) ∧
    (∃ F : UnitLp p → SeqSpace p, 0 < oscillation F ∧ oscillation F ≠ ∞ ∧
      kappa F = oscillation F ∧ kappaExact F = oscillation F) := by
  constructor
  · intro F
    obtain ⟨ι,hi⟩ := mixed_isometry hp
    exact unitLp_of_estimates hp F ι hi (sequence_signed hp)
      (centerEstimates (by linarith) (by linarith) _)
  · have : Fact (p ≠ ∞) := ⟨by intro h; norm_num [h] at hp⟩
    obtain ⟨F,hk,he,ho⟩ := unitLp_sharpness p p
    refine ⟨F,?_,?_,hk.trans ho.symm,he.trans ho.symm⟩
    · rw [ho, ENNReal.ofReal_pos]
      unfold spacing
      positivity
    · rw [ho]; exact ENNReal.ofReal_ne_top


/-- Sharpness for the other source in Theorem B(i). -/
theorem mixed_sharpness (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] [Fact (p ≠ ∞)]
    [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : Mixed p → SeqSpace q, kappa F = ENNReal.ofReal (spacing q) ∧
      kappaExact F = ENNReal.ofReal (spacing q) ∧
      oscillation F = ENNReal.ofReal (spacing q) := by
  have : TopologicalSpace.SeparableSpace (Mixed p) :=
    (mixedLinearIsometry p).isometry.isEmbedding.separableSpace
  apply sharpness
  intro t ht
  let y : SeqSpace 2 := lp.single (E := fun _ : ℕ => ℝ) 2 0 t
  let x : Mixed p := lp.single (E := fun _ : ℕ => SeqSpace 2) p 0 y
  refine ⟨x, 0, ?_⟩
  rw [dist_zero_right]
  unfold x y
  rw [lp.norm_single (zero_lt_one.trans_le hp.out), lp.norm_single (by norm_num),
    Real.norm_eq_abs, abs_of_pos ht]

end LpCoarse
