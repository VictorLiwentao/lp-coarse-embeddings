module

public import LpCoarse.Conditional

/-!
Checked reductions for Wentao Li's *A sharp obstruction to coarse embeddings of
Lp into ℓp above two*. The two main reductions below are conditional.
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

end LpCoarse
