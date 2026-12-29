module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

/-!
Exact-sphere separation, ordinary compression, and small-scale oscillation.
Extended nonnegative reals allow unbounded oscillation and empty spheres.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open scoped ENNReal

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

def small (F : X → Y) (r : ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (_ : dist x y ≤ r), edist (F x) (F y)

def oscillation (F : X → Y) : ℝ≥0∞ := ⨅ r > (0 : ℝ), small F r

def sphere (F : X → Y) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (x : X) (y : X) (_ : dist x y = t), edist (F x) (F y)

def compression (F : X → Y) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (x : X) (y : X) (_ : t ≤ dist x y), edist (F x) (F y)

def kappaExact (F : X → Y) : ℝ≥0∞ := ⨆ t > (0 : ℝ), sphere F t

def kappa (F : X → Y) : ℝ≥0∞ := ⨆ t > (0 : ℝ), compression F t

theorem kappa_le_exact (F : X → Y) : kappa F ≤ kappaExact F := by
  apply iSup_mono
  intro t
  apply iSup_mono
  intro _
  exact le_iInf fun x => le_iInf fun y => le_iInf fun h =>
    iInf_le_of_le x <| iInf_le_of_le y <| iInf_le _ h.ge

/-- A strict two-scale separation gap. -/
def Gap (F : X → Y) : Prop :=
  ∃ t r η l : ℝ, 0 < t ∧ 0 < r ∧ 0 < η ∧ η < l ∧
    (∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) ∧
    (∀ x y, dist x y = t → l ≤ dist (F x) (F y))

theorem obstruction_iff (F : X → Y) :
    kappaExact F ≤ oscillation F ↔ ¬ Gap F := by
  constructor
  · rintro h ⟨t,r,η,l,ht,hr,hη,hl,hnear,hfar⟩
    have h₁ : ENNReal.ofReal l ≤ kappaExact F := by
      refine le_iSup_of_le t <| le_iSup_of_le ht <| le_iInf fun x => le_iInf fun y =>
        le_iInf fun hxy => ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hfar x y hxy)
    have h₂ : oscillation F ≤ ENNReal.ofReal η := by
      refine iInf_le_of_le r <| iInf_le_of_le hr <| iSup_le fun x => iSup_le fun y =>
        iSup_le fun hxy => ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (hnear x y hxy)
    exact ((ENNReal.ofReal_lt_ofReal_iff (hη.trans hl)).mpr hl).not_ge
      (h₁.trans (h.trans h₂))
  · intro h
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    apply le_iInf
    intro r
    apply le_iInf
    intro hr
    by_contra! hlt
    obtain ⟨η, _, hη, hη'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨l, _, hl, hl'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη'
    have hηp := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hη)
    have hlp := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hl)
    refine h ⟨t,r,η,l,ht,hr,hηp,(ENNReal.ofReal_lt_ofReal_iff hlp).mp hl,?_,?_⟩
    · intro x y hxy
      apply (ENNReal.ofReal_le_ofReal_iff hηp.le).mp
      rw [← edist_dist]
      exact le_trans (le_iSup_of_le x <| le_iSup_of_le y <| le_iSup (fun _ : dist x y ≤ r => edist (F x) (F y)) hxy) hη.le
    · intro x y hxy
      apply (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp
      rw [← edist_dist]
      exact hl'.le.trans (iInf_le_of_le x <| iInf_le_of_le y <| iInf_le _ hxy)

theorem transfer {ι : Z → X} (hι : Isometry ι) (F : X → Y)
    (h : kappaExact (F ∘ ι) ≤ oscillation (F ∘ ι)) :
    kappaExact F ≤ oscillation F := by
  rw [obstruction_iff] at h ⊢
  rintro ⟨t,r,η,l,ht,hr,hη,hl,hnear,hfar⟩
  exact h ⟨t,r,η,l,ht,hr,hη,hl,
    fun x y hxy => hnear _ _ ((hι.dist_eq x y).le.trans hxy),
    fun x y hxy => hfar _ _ ((hι.dist_eq x y).trans hxy)⟩

/-- Bornologous and uniformly divergent at large distances. -/
def CoarseEmbedding (F : X → Y) : Prop :=
  (∀ r : ℝ, 0 < r → ∃ M : ℝ, ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ M) ∧
  (∀ M : ℝ, ∃ t : ℝ, ∀ x y, t ≤ dist x y → M ≤ dist (F x) (F y))

theorem no_coarse {F : X → Y} (h : kappaExact F ≤ oscillation F) :
    ¬ CoarseEmbedding F := by
  intro hc
  obtain ⟨M, hm⟩ := hc.1 1 zero_lt_one
  obtain ⟨t, ht⟩ := hc.2 (max 1 M + 1)
  exact (obstruction_iff F).mp h ⟨max 1 t,1,max 1 M,max 1 M + 1,
    lt_max_of_lt_left zero_lt_one,zero_lt_one,lt_max_of_lt_left zero_lt_one,
    lt_add_one _,fun x y hxy => (hm x y hxy).trans (le_max_right _ _),
    fun x y hxy => ht x y ((le_max_right _ _).trans hxy.ge)⟩

theorem no_uniform {F : X → Y} (h : kappaExact F ≤ oscillation F) :
    ¬ IsUniformEmbedding F := by
  intro hu
  obtain ⟨_,h₁,h₂⟩ := Metric.isUniformEmbedding_iff.mp hu
  obtain ⟨l,hl,hfar⟩ := h₂ 1 zero_lt_one
  obtain ⟨r,hr,hnear⟩ := Metric.uniformContinuous_iff.mp h₁ (l/2) (half_pos hl)
  exact (obstruction_iff F).mp h ⟨1,r/2,l/2,l,zero_lt_one,half_pos hr,half_pos hl,
    half_lt_self hl,fun _ _ hxy => (hnear (hxy.trans_lt (half_lt_self hr))).le,
    fun _ _ hxy => le_of_not_gt fun hf => hxy.not_lt (hfar hf)⟩

end LpCoarse
