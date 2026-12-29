module

public import LpCoarse.PairGain
public import LpCoarse.CommonTests

/-! Combining both costs on exactly the same pairs. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Pair
open Fn
open scoped ENNReal

lemma merge {x y p a b c d C α R : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hr : 1 ≤ R)
    (ho : R^p ≤ C*d) (hα' : α ≤ C*R^2)
    (he : d*c ≤ α*a*R^(x-2) + α*b*R^(y-2)) :
    R^p*c ≤ C*C*(a+b)*R^(max x y) := by
  have hr' := zero_lt_one.trans_le hr
  have h1 (t u : ℝ) (ht : 0 < t) (hu : u ≤ max x y) :
      α*t*R^(u-2) ≤ C*t*R^(max x y) := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα' ht.le)
      (by positivity : 0 ≤ R^(u-2))).trans
    rw [show C*R^2*t*R^(u-2) = C*t*R^u by
      rw [show R^u = R^2 * R^(u-2) by rw [← Real.rpow_two,← Real.rpow_add hr',add_sub_cancel]]
      ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hu) (by positivity)
  have hh := he.trans (add_le_add (h1 a x ha (le_max_left _ _)) (h1 b y hb (le_max_right _ _)))
  linarith only [mul_le_mul_of_nonneg_left hh hC.le,mul_le_mul_of_nonneg_right ho hc.le]

variable {p q s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hs1 : Fact (1 ≤ s)]
  [hsf : Fact (s ≠ ∞)]

theorem common (hp : 2 < p.toReal) (hq : 2 < q.toReal) (hg : 4 - 4/q.toReal < p.toReal)
    (hs : s.toReal < p.toReal) (F : Mixed p → SeqSpace q) (G : Mixed p → UnitLp s)
    {t r η l : ℝ} (ht : 0 < t) (hr : 0 < r) (hη : 0 < η)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (hn' : ∀ x y, dist x y ≤ r → dist (G x) (G y) ≤ η)
    (hf : ∀ x y, dist x y = t → l ≤ dist (F x) (F y)^q.toReal + dist (G x) (G y)^s.toReal) :
    l ≤ η^q.toReal + η^s.toReal := by
  by_contra! hgap
  obtain ⟨ε,hε,hε',hgap'⟩ := gap_tolerance (by positivity) hgap
  have hh : ∃ u : ℝ, s.toReal ≤ u ∧ u < p.toReal ∧ ScalarBound s.toReal u := by
    rcases le_or_gt s.toReal 2 with h|h
    · exact ⟨2,h,hp,scalar_low (ENNReal.toReal_pos (zero_lt_one.trans_le hs1.out).ne' hsf.out) h⟩
    · exact ⟨s.toReal,le_rfl,hs,scalar_high h⟩
  obtain ⟨u,hu,hu',hscalar⟩ := hh
  obtain ⟨K,hK,hsc⟩ := hscalar ε hε
  obtain ⟨A⟩ := sequence_signed hq ε hε
  obtain ⟨B,C,hB,hC,hT⟩ := common_tests G (by linarith)
    (blockEstimate (by linarith) (by linarith) F) ht hr hη hn hn'
  have hm := A.pos
  let a := A.M * (2*A.M*η^2*(1+C))
  let b := K*(η^s.toReal+2*B^s.toReal)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hx := max_lt hg hu'
  apply exponent_contradiction (B := C*C*(a+b)) hx (by positivity) hgap'
  intro N
  obtain ⟨R,hN,hR,T,hy⟩ := hT N
  have hR' := zero_lt_one.trans_le hR
  let D := Fin T.d
  let J := fun i => Fin (T.width i)
  have he : ∀ i, Even (Fintype.card (J i)) := by simpa [J] using T.even
  have hb' : ∀ i, mass (T.b i) = T.α * Fintype.card (J i) := by simpa [J] using T.count
  have hd := damping (D := D) (J := J) T.b he T.α T.pos T.half hb'
  have hα : 0 < 2/T.α := div_pos (by norm_num) T.pos
  have hw := lift_cost (hsc hα hR hd) (G ∘ T.x) (G 0)
  have h1 := seq_gain hα hR' hq hη hd A (F ∘ T.x) T.z T.moment
    (fun w g => hn _ _ (T.near w g))
  have h2 := fn_gain hα hK hR hB hu _ _ hw (fun w g => hn' _ _ (T.near w g)) hy
  have hc := combine hε hε' (by linarith : 0 ≤ q.toReal) (F ∘ T.x) (G ∘ T.x)
    (fun w g => hn _ _ (T.near w g)) (fun w g => hn' _ _ (T.near w g))
    (fun i w g => hf _ _ (T.far i w g)) h1 h2
  simp only [Fintype.card_fin] at hc
  refine ⟨R,hN,hR',merge ha hb hgap' hC hR T.order T.rate ?_⟩
  rw [show 4-4/q.toReal-2 = 2-4/q.toReal by ring]
  exact hc

end LpCoarse.Pair
