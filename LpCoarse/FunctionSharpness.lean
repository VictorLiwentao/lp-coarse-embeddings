module

public import LpCoarse.FunctionBound

/-! Sharpness on both sources. The Gaussian isometry at exponent q
transports disjoint unit rows to an equilateral set in the interval space. -/

@[expose] public section
noncomputable section

namespace LpCoarse
open MeasureTheory TopologicalSpace
open scoped ENNReal

def functionAxis (q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (q ≠ ∞)] (i : ℕ) : UnitLp q :=
  mixedLinearIsometry q (lp.single (E := fun _ : ℕ => SeqSpace 2) q i (axis 2 0))

theorem functionAxis_dist (q : ℝ≥0∞) [hq : Fact (1 ≤ q)] [hf : Fact (q ≠ ∞)]
    {i j : ℕ} (h : i ≠ j) : dist (functionAxis q i) (functionAxis q j) = spacing q := by
  have hp := ENNReal.toReal_pos (zero_lt_one.trans_le hq.out).ne' hf.out
  have he : ‖axis 2 0‖ = 1 := by
    rw [axis,lp.norm_single (by norm_num)]
    norm_num
  rw [functionAxis,functionAxis,(mixedLinearIsometry q).isometry.dist_eq,
    dist_eq_norm,lp.norm_eq_tsum_rpow hp,tsum_eq_sum (s := {i,j})]
  · rw [Finset.sum_pair h]
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rw [lp.single_apply_self, lp.single_apply_self,
      lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h.symm]
    norm_num [spacing,he]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rw [lp.single_apply_ne _ _ _ hk.1, lp.single_apply_ne _ _ _ hk.2]
    simp [Real.zero_rpow hp.ne']

theorem function_sharpness (X : Type*) [MetricSpace X] [Nonempty X] [SeparableSpace X] [PreconnectedSpace X] (hs : ∀ t : ℝ, 0 < t → ∃ x y : X, dist x y = t)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : X → UnitLp q, kappa F = ENNReal.ofReal (spacing q) ∧
      kappaExact F = ENNReal.ofReal (spacing q) ∧
      oscillation F = ENNReal.ofReal (spacing q) := by
  obtain ⟨c,hc⟩ := small_partition X
  let F := functionAxis q ∘ c
  let a := ENNReal.ofReal (spacing q)
  have hd : ∀ x y : X, c x ≠ c y → edist (F x) (F y) = a := by
    intro x y h
    rw [edist_dist]
    exact congrArg ENNReal.ofReal (functionAxis_dist q h)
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

theorem unitLp_function_sharpness (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] [hf : Fact (p ≠ ∞)]
    [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : UnitLp p → UnitLp q, kappa F = ENNReal.ofReal (spacing q) ∧
      kappaExact F = ENNReal.ofReal (spacing q) ∧
      oscillation F = ENNReal.ofReal (spacing q) := by
  apply function_sharpness
  intro t ht
  refine ⟨Lp.const p _ t, 0, ?_⟩
  rw [dist_zero_right, Lp.norm_const' _ _ _ (zero_lt_one.trans_le hp.out).ne' hf.out]
  simp [Measure.real, Real.volume_Icc, abs_of_pos ht]

theorem mixed_function_sharpness (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] [Fact (p ≠ ∞)]
    [Fact (1 ≤ q)] [Fact (q ≠ ∞)] :
    ∃ F : Mixed p → UnitLp q, kappa F = ENNReal.ofReal (spacing q) ∧
      kappaExact F = ENNReal.ofReal (spacing q) ∧
      oscillation F = ENNReal.ofReal (spacing q) := by
  have : TopologicalSpace.SeparableSpace (Mixed p) :=
    (mixedLinearIsometry p).isometry.isEmbedding.separableSpace
  apply function_sharpness
  intro t ht
  let y : SeqSpace 2 := lp.single (E := fun _ : ℕ => ℝ) 2 0 t
  let x : Mixed p := lp.single (E := fun _ : ℕ => SeqSpace 2) p 0 y
  refine ⟨x, 0, ?_⟩
  rw [dist_zero_right]
  unfold x y
  rw [lp.norm_single (zero_lt_one.trans_le hp.out), lp.norm_single (by norm_num),
    Real.norm_eq_abs, abs_of_pos ht]

end LpCoarse
