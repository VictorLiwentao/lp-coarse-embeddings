module
public import LpCoarse.CommonObstruction

/-! Theorem C, nonembedding into a sequence space plus an interval
function space. The product carries the maximum metric. -/

@[expose] public section
noncomputable section

namespace LpCoarse
open scoped ENNReal

variable {p q s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hs1 : Fact (1 ≤ s)]
  [hsf : Fact (s ≠ ∞)]

theorem mixed_pair_bound (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hg : 4 - 4/q.toReal < p.toReal) (hs : s.toReal < p.toReal)
    (F : Mixed p → SeqSpace q × UnitLp s)
    {t r η l : ℝ} (ht : 0 < t) (hr : 0 < r) (hη : 0 < η) (hl : 0 < l)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (hf : ∀ x y, dist x y = t → l ≤ dist (F x) (F y)) :
    min (l^q.toReal) (l^s.toReal) ≤ η^q.toReal + η^s.toReal := by
  apply Pair.common hp hq hg hs (fun x => (F x).1) (fun x => (F x).2) ht hr hη
    (fun x y h => (max_le_iff.mp (hn x y h)).1) (fun x y h => (max_le_iff.mp (hn x y h)).2)
  intro x y h
  have H := hf x y h
  rw [Prod.dist_eq,le_max_iff] at H
  rcases H with h1|h2
  · exact (min_le_left _ _).trans
      (le_add_of_le_of_nonneg (Real.rpow_le_rpow hl.le h1 ENNReal.toReal_nonneg) (by positivity))
  · exact (min_le_right _ _).trans
      (le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow hl.le h2 ENNReal.toReal_nonneg))

theorem mixed_directSum (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hg : 4 - 4/q.toReal < p.toReal) (hs : s.toReal < p.toReal)
    (F : Mixed p → SeqSpace q × UnitLp s) :
    ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  have hq' : 1 ≤ q.toReal := by linarith
  have hs' : 1 ≤ s.toReal := by simpa using ENNReal.toReal_mono hsf.out hs1.out
  constructor
  · intro hc
    obtain ⟨M,hM⟩ := hc.1 1 zero_lt_one
    let η := max 1 M
    have hη : 0 < η := lt_max_of_lt_left zero_lt_one
    let l := η^q.toReal + η^s.toReal + 1
    have hl : 1 ≤ l := by unfold l; exact le_add_of_nonneg_left (by positivity)
    obtain ⟨t,ht⟩ := hc.2 l
    have h := mixed_pair_bound hp hq hg hs F (show 0 < max 1 t from lt_max_of_lt_left zero_lt_one)
      zero_lt_one hη (zero_lt_one.trans_le hl)
      (fun x y h => (hM x y h).trans (le_max_right _ _))
      (fun x y h => ht x y ((le_max_right _ _).trans h.ge))
    have h' (v : ℝ) (hv : 1 ≤ v) : l ≤ l^v := by
      simpa using Real.rpow_le_rpow_of_exponent_le hl hv
    have := (le_min (h' _ hq') (h' _ hs')).trans h
    unfold l at this
    linarith
  · intro hu
    obtain ⟨_,h₁,h₂⟩ := Metric.isUniformEmbedding_iff.mp hu
    obtain ⟨l,hl,hfar⟩ := h₂ 1 zero_lt_one
    let A := min (l^q.toReal) (l^s.toReal)
    let η := min 1 (A/3)
    have hA : 0 < A := by unfold A; positivity
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨r,hr,hnear⟩ := Metric.uniformContinuous_iff.mp h₁ η hη
    have h := mixed_pair_bound hp hq hg hs F zero_lt_one (half_pos hr) hη hl
      (fun _ _ hxy => (hnear (hxy.trans_lt (half_lt_self hr))).le)
      (fun _ _ hxy => le_of_not_gt fun h => hxy.not_lt (hfar h))
    have h' (v : ℝ) (hv : 1 ≤ v) : η^v ≤ η := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hη (show η ≤ 1 from min_le_left _ _) hv
    have ha : A ≤ η + η := h.trans (add_le_add (h' _ hq') (h' _ hs'))
    linarith [show η ≤ A/3 from min_le_right _ _]

theorem unitLp_directSum (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hg : 4 - 4/q.toReal < p.toReal) (hs : s.toReal < p.toReal)
    (F : UnitLp p → SeqSpace q × UnitLp s) :
    ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  obtain ⟨ι,hi⟩ := mixed_isometry hp
  obtain ⟨hc,hu⟩ := mixed_directSum hp hq hg hs (F ∘ ι)
  constructor
  · intro h
    apply hc
    constructor
    · intro r hr
      obtain ⟨M,hM⟩ := h.1 r hr
      exact ⟨M,fun x y hxy => hM _ _ ((hi.dist_eq x y).le.trans hxy)⟩
    · intro M
      obtain ⟨t,ht⟩ := h.2 M
      exact ⟨t,fun x y hxy => ht _ _ (hxy.trans (hi.dist_eq x y).ge)⟩
  · exact fun h => hu (h.comp hi.isUniformEmbedding)

end LpCoarse
