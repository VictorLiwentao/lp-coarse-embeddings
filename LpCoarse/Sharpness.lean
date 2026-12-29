module

public import LpCoarse.Coefficients
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
Sharpness of the coefficient one, by a countable small-diameter partition
and disjoint coordinate vectors. This part is unconditional.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open MeasureTheory TopologicalSpace
open scoped ENNReal

abbrev SeqSpace (q : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) q
abbrev UnitLp (p : ℝ≥0∞) := Lp ℝ p (volume.restrict (Set.Icc (0 : ℝ) 1))

def axis (q : ℝ≥0∞) (i : ℕ) : SeqSpace q :=
  lp.single (E := fun _ : ℕ => ℝ) q i 1

def spacing (q : ℝ≥0∞) : ℝ := 2 ^ (1 / q.toReal)

theorem spacing_pos (q : ℝ≥0∞) : 0 < spacing q := by
  unfold spacing
  positivity

theorem axis_dist (q : ℝ≥0∞) [hq : Fact (1 ≤ q)] [hf : Fact (q ≠ ∞)]
    {i j : ℕ} (h : i ≠ j) : dist (axis q i) (axis q j) = spacing q := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le hq.out).ne' hf.out
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow hp, tsum_eq_sum (s := {i,j})]
  · rw [Finset.sum_pair h]
    simp only [axis, lp.coeFn_sub, Pi.sub_apply]
    rw [lp.single_apply_self, lp.single_apply_self,
      lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h.symm]
    norm_num [spacing]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [axis, lp.coeFn_sub, Pi.sub_apply]
    rw [lp.single_apply_ne _ _ _ hk.1, lp.single_apply_ne _ _ _ hk.2]
    simp [Real.zero_rpow hp.ne']

variable (X : Type*) [MetricSpace X] [Nonempty X] [SeparableSpace X]

theorem small_partition : ∃ c : X → ℕ, ∀ x y, 1 ≤ dist x y → c x ≠ c y := by
  choose c hc using fun x => Metric.denseRange_iff.mp (denseRange_denseSeq X) x
    (1/2) (by norm_num)
  refine ⟨c, fun x y hxy he => ?_⟩
  have hx := hc x
  rw [he] at hx
  linarith [hc y, dist_triangle_right x y (denseSeq X (c y))]

theorem sharpness [PreconnectedSpace X] (hs : ∀ t : ℝ, 0 < t → ∃ x y : X, dist x y = t)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : X → SeqSpace q, kappa F = ENNReal.ofReal (spacing q) ∧
      kappaExact F = ENNReal.ofReal (spacing q) ∧
      oscillation F = ENNReal.ofReal (spacing q) := by
  obtain ⟨c,hc⟩ := small_partition X
  let F := axis q ∘ c
  let a := ENNReal.ofReal (spacing q)
  have hd : ∀ x y : X, c x ≠ c y → edist (F x) (F y) = a := by
    intro x y h
    rw [edist_dist]
    exact congrArg ENNReal.ofReal (axis_dist q h)
  have hu : ∀ x y : X, edist (F x) (F y) ≤ a := by
    intro x y
    by_cases h : c x = c y
    · simp [F, h]
    · exact (hd x y h).le
  have hlo : a ≤ kappa F := by
    refine le_iSup_of_le (1 : ℝ) <| le_iSup_of_le zero_lt_one <|
      le_iInf fun x => le_iInf fun y => le_iInf fun h => (hd x y (hc x y h)).ge
  have hhi : kappaExact F ≤ a := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    obtain ⟨x,y,hxy⟩ := hs t ht
    exact iInf_le_of_le x <| iInf_le_of_le y <| iInf_le_of_le hxy (hu _ _)
  have hω : oscillation F ≤ a := by
    exact iInf_le_of_le (1 : ℝ) <| iInf_le_of_le zero_lt_one <|
      iSup_le fun x => iSup_le fun y => iSup_le fun _ => hu x y
  refine ⟨F,le_antisymm ((kappa_le_exact F).trans hhi) hlo,
    le_antisymm hhi (hlo.trans (kappa_le_exact F)), le_antisymm hω ?_⟩
  refine le_iInf fun r => le_iInf fun hr => ?_
  have hp : ∃ x y, dist x y ≤ r ∧ c x ≠ c y := by
    by_contra! hn
    have hl : IsLocallyConstant c := by
      rw [IsLocallyConstant.iff_eventually_eq]
      exact fun x => Metric.eventually_nhds_iff.mpr ⟨r,hr,fun {y} hy => hn y x hy.le⟩
    obtain ⟨x,y,hxy⟩ := hs 1 zero_lt_one
    exact hc x y hxy.ge (hl.apply_eq_of_preconnectedSpace x y)
  obtain ⟨x,y,hxy,hne⟩ := hp
  exact le_iSup_of_le x <| le_iSup_of_le y <| le_iSup_of_le hxy (hd _ _ hne).ge

/-- In particular this includes the equal-exponent sharpness claim in Theorem A. -/
theorem unitLp_sharpness (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] [hf : Fact (p ≠ ∞)]
    [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : UnitLp p → SeqSpace q, kappa F = ENNReal.ofReal (spacing q) ∧
      kappaExact F = ENNReal.ofReal (spacing q) ∧
      oscillation F = ENNReal.ofReal (spacing q) := by
  apply sharpness
  intro t ht
  refine ⟨Lp.const p _ t, 0, ?_⟩
  rw [dist_zero_right, Lp.norm_const' _ _ _ (zero_lt_one.trans_le hp.out).ne' hf.out]
  simp [Measure.real, Real.volume_Icc, abs_of_pos ht]

end LpCoarse
