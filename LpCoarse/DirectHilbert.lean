module
public import LpCoarse.DirectSum

/-! The sequence-Hilbert corollary of the direct-sum nonembedding. -/

@[expose] public section
noncomputable section

namespace LpCoarse
open scoped ENNReal
local instance : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩


lemma seqTwo_in_unitLpTwo : ∃ ι : SeqSpace 2 → UnitLp 2, Isometry ι := by
  let ι := lp.single (E := fun _ : ℕ => SeqSpace 2) 2 0
  have hi : Isometry ι := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm]
    unfold ι
    rw [← lp.single_sub,lp.norm_single (by norm_num)]
  exact ⟨_,(mixedLinearIsometry 2).isometry.comp hi⟩

lemma seqTwo_transfer {X : Type} [MetricSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : ∀ G : X → SeqSpace p × UnitLp 2, ¬ CoarseEmbedding G ∧ ¬ IsUniformEmbedding G)
    (F : X → SeqSpace p × SeqSpace 2) :
    ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  obtain ⟨ι,hi⟩ := seqTwo_in_unitLpTwo
  let j : SeqSpace p × SeqSpace 2 → SeqSpace p × UnitLp 2 := Prod.map id ι
  have hj : Isometry j := isometry_id.prodMap hi
  obtain ⟨hc,hu⟩ := h (j ∘ F)
  constructor
  · intro hh
    apply hc
    simpa only [CoarseEmbedding,Function.comp_apply,hj.dist_eq] using hh
  · exact fun hh => hu (hj.isUniformEmbedding.comp hh)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem mixed_seqTwo (hp : 2 < p.toReal) (F : Mixed p → SeqSpace p × SeqSpace 2) :
    ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F :=
  seqTwo_transfer (mixed_directSum hp hp (diagonal_gap hp) (s := 2) (by simpa using hp)) F

theorem unitLp_seqTwo (hp : 2 < p.toReal) (F : UnitLp p → SeqSpace p × SeqSpace 2) :
    ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F :=
  seqTwo_transfer (unitLp_directSum hp hp (diagonal_gap hp) (s := 2) (by simpa using hp)) F

end LpCoarse
