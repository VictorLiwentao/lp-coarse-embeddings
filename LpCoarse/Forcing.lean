module

public import LpCoarse.Arrays
public import LpCoarse.Coefficients
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
From signed quadratic approximation and finite tests to the sharp obstruction.

The hypotheses `SignedApproximation` and `HasTests` are analytic inputs.
The Walsh inequality itself is proved separately, with the actual fixed-size law.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A centered Hilbert representation at relative tolerance ε.
The power of a sum in the manuscript's local Lipschitz bound is replaced
by a sum of powers, at the cost of a constant depending on q. -/
structure Approx (Y : Type*) [MetricSpace Y] (q ε : ℝ) where
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ
  Φ : Y → Y → H
  M : ℝ
  pos : 0 < M
  bound : ∀ v, |B v v| ≤ M * ‖v‖ ^ 2
  error : ∀ z u v, let w := Φ z u - Φ z v
                   |B w w - dist u v ^ q| ≤ ε * dist u v ^ q
  lip : ∀ z u v, ‖Φ z u - Φ z v‖ ^ 2 ≤
    M * dist u v ^ 2 * (dist u z ^ (q - 2) + dist v z ^ (q - 2))

attribute [instance] Approx.norm Approx.inner

def SignedApproximation (Y : Type*) [MetricSpace Y] (q : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Nonempty (Approx Y q ε)

/-- Geometric and moment data for a single array. `R` is a scale parameter
comparable to the array radius. The only estimate required on F at this
stage is the centered q-moment over all input signs, not a Walsh estimate. -/
structure Test (F : X → Y) (p q t r C R : ℝ) where
  d : ℕ
  k : ℕ
  width : Fin k → ℕ
  even : ∀ i, Even (width i)
  b : ∀ i, Cube (Fin (width i))
  α : ℝ
  pos : 0 < α
  half : α ≤ 1 / 2
  count : ∀ i, mass (b i) = α * width i
  order : R ^ p ≤ C * d
  rate : 2 / α ≤ C * R ^ 2
  x : Cube (Position (Fin d) (fun i => Fin (width i))) → X
  z : Y
  near : ∀ w g, dist (x (flip g (noise b w))) (x g) ≤ r
  far : ∀ a w g, dist (x (flip g (flip (noise b w) (negateRow a)))) (x g) = t
  moment : (∑ g, dist (F (x g)) z ^ q) ≤
    Fintype.card (Cube (Position (Fin d) (fun i => Fin (width i)))) * (C * R ^ 2)

/-- The supply of tests required at each near scale for a fixed map.
In particular this imposes no lower bound on image distances. -/
def HasTests (F : X → Y) (p q : ℝ) : Prop :=
  ∀ t r η : ℝ, 0 < t → 0 < r → 0 < η →
    (∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, ∃ R : ℝ, N < R ∧ Nonempty (Test F p q t r C R)

variable {p q t r C R η l ε : ℝ} {F : X → Y}

/-- A threshold at R^(2/q) converts the q-moment to a (q-2)-moment. -/
theorem lower_power (hq : 2 < q) (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a) :
    a ^ (q - 2) ≤ R ^ (2 - 4/q) + a ^ q / R ^ (4/q) := by
  have hq₀ : 0 < q := by linarith
  rcases le_total a (R ^ (2/q)) with h|h
  · have hx := Real.rpow_le_rpow ha h (sub_nonneg.mpr hq.le)
    rw [← Real.rpow_mul hR.le, show (2/q)*(q-2) = 2 - 4/q by field_simp; ring] at hx
    exact hx.trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hx := pow_le_pow_left₀ (by positivity) h 2
    rw [← Real.rpow_two, ← Real.rpow_mul hR.le,
      show 2/q * 2 = 4/q by ring, ← Real.rpow_two] at hx
    have hap : 0 < a := (Real.rpow_pos_of_pos hR _).trans_le h
    exact (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg ha (q-2))).trans_eq
      (by rw [← Real.rpow_add hap, sub_add_cancel])

theorem moment_bound {I : Type} [Fintype I] (u : I → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hq : 2 < q) (hR : 0 < R)
    (hm : ∑ i, u i ^ q ≤ Fintype.card I * (C * R ^ 2)) :
    (∑ i, u i ^ (q - 2)) ≤ Fintype.card I * ((1+C) * R ^ (2 - 4/q)) := by
  apply (sum_le_sum (s := univ) (fun i _ => lower_power hq hR (hu i))).trans
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, Real.rpow_sub hR]
  have hx := div_le_div_of_nonneg_right hm (by positivity : 0 ≤ R ^ (4/q))
  rw [Real.rpow_two]
  simp only [div_eq_mul_inv] at hx ⊢
  linarith

section Estimate

variable {I : Type} [Fintype I] [DecidableEq I]

theorem diff_sum_le (A : Approx Y q ε) (f : Cube I → Y) (z : Y)
    (hη : 0 < η) (h : Cube I) (hn : ∀ g, dist (f (flip g h)) (f g) ≤ η)
    (hm : ∑ g, dist (f g) z ^ (q - 2) ≤ Fintype.card (Cube I) * C) :
    (∑ g, ‖diff (A.Φ z ∘ f) h g‖ ^ 2) ≤
      Fintype.card (Cube I) * (2 * A.M * η ^ 2 * C) := by
  let v := fun g => dist (f g) z ^ (q-2)
  have he : ∀ g, ‖diff (A.Φ z ∘ f) h g‖ ^ 2 ≤ A.M * η ^ 2 * (v (flip g h) + v g) := by
    intro g
    apply (A.lip z (f (flip g h)) (f g)).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hn g) 2) A.pos.le)
      (by positivity)
  apply (sum_le_sum (s := univ) (fun g _ => he g)).trans
  rw [← mul_sum, sum_add_distrib, show ∑ g, v (flip g h) = ∑ g, v g from
    Equiv.sum_comp (shift h) v]
  have hm' : ∑ g, v g ≤ Fintype.card (Cube I) * C := hm
  have hp := A.pos
  linarith only [mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ A.M * η^2)]

theorem diff_sum_ge (A : Approx Y q ε) (f : Cube I → Y) (z : Y)
    (hq : 2 < q) (hε : 0 < ε) (hε' : ε < 1) (hη : 0 < η) (hl : η < l)
    (h h' : Cube I) (hn : ∀ g, dist (f (flip g h)) (f g) ≤ η)
    (hf : ∀ g, l ≤ dist (f (flip g h')) (f g)) :
    Fintype.card (Cube I) * ((1-ε) * l^q - (1+ε) * η^q) ≤
      energy A.B (A.Φ z ∘ f) h' - energy A.B (A.Φ z ∘ f) h := by
  have hq₀ : 0 ≤ q := by linarith
  have he : ∀ g, (1-ε) * l^q - (1+ε) * η^q ≤
      A.B (diff (A.Φ z ∘ f) h' g) (diff (A.Φ z ∘ f) h' g) -
      A.B (diff (A.Φ z ∘ f) h g) (diff (A.Φ z ∘ f) h g) := by
    intro g
    apply sub_le_sub
    · apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hη.trans hl).le (hf g) hq₀)
        (sub_nonneg.mpr hε'.le)).trans
      simp only [diff, Function.comp_apply]
      linarith only [(abs_le.mp (A.error z (f (flip g h')) (f g))).1]
    · apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hn g) hq₀)
        (by positivity : 0 ≤ 1 + ε))
      simp only [diff, Function.comp_apply]
      linarith only [(abs_le.mp (A.error z (f (flip g h)) (f g))).2]
  simpa only [sum_const, nsmul_eq_mul, card_univ, sum_sub_distrib, energy]
    using sum_le_sum (s := univ) (fun g _ => he g)

end Estimate

theorem forced (A : Approx Y q ε) (T : Test F p q t r C R)
    (hq : 2 < q) (hε : 0 < ε) (hε' : ε < 1) (hη : 0 < η) (hl : η < l)
    (hC : 0 < C) (hR : 0 < R)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (hf : ∀ x y, dist x y = t → l ≤ dist (F x) (F y)) :
    T.d * ((1-ε) * l^q - (1+ε) * η^q) ≤
      (C * R ^ 2) * A.M * (2 * A.M * η ^ 2 * ((1+C) * R ^ (2 - 4/q))) := by
  let D := Fin T.d
  let J := fun i => Fin (T.width i)
  let G := Cube (Position D J)
  let W := Permutations D J
  let f : G → Y := F ∘ T.x
  let V := A.Φ T.z ∘ f
  have he : ∀ i, Even (Fintype.card (J i)) := by simpa [J] using T.even
  have hb : ∀ i, mass (T.b i) = T.α * Fintype.card (J i) := by simpa [J] using T.count
  have hw := fixedSizeWalsh (J := J) T.b he T.α T.pos T.half hb A.B A.M A.bound V
  have hm := moment_bound (fun g => dist (f g) T.z) (fun _ => dist_nonneg) hq hR T.moment
  have hnear : ∀ (w : W) g, dist (f (flip g (noise T.b w))) (f g) ≤ η :=
    fun w g => hn _ _ (T.near w g)
  have hu := sum_le_sum (s := univ) (fun w _ =>
    diff_sum_le A f T.z hη _ (hnear w) hm)
  have hb' := sum_le_sum (s := (univ : Finset D)) (fun a _ =>
    sum_le_sum (s := (univ : Finset W)) (fun w _ =>
      diff_sum_ge A f T.z hq hε hε' hη hl _ _ (hnear w)
        (fun g => hf _ _ (T.far a w g))))
  have hp := A.pos
  have hp' := T.pos
  have ht := (hb'.trans (le_abs_self _)).trans (hw.trans
    (mul_le_mul_of_nonneg_left hu (by positivity)))
  simp only [sum_const, card_univ, nsmul_eq_mul, D, Fintype.card_fin] at ht
  have hc : 0 < (Fintype.card W : ℝ) * Fintype.card G := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right T.rate hp.le) (by positivity))
  apply le_of_mul_le_mul_left _ hc
  convert ht using 1 <;> ring

theorem gap_tolerance {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < (1-ε)*b - (1+ε)*a := by
  have hb := ha.trans hab
  have hh : 0 < 2 * (a+b) := by positivity
  refine ⟨(b-a)/(2*(a+b)), div_pos (sub_pos.mpr hab) hh, ?_, ?_⟩
  · rw [div_lt_iff₀ hh]
    linarith
  · have h := div_mul_cancel₀ (b-a) hh.ne'
    linarith

theorem exponent_contradiction {u B c : ℝ} (h : u < p) (hB : 0 < B) (hc : 0 < c)
    (hlarge : ∀ N : ℝ, ∃ R : ℝ, N < R ∧ 0 < R ∧ R^p * c ≤ B * R^u) :
    False := by
  have hg := sub_pos.mpr h
  have hb := div_pos hB hc
  obtain ⟨R,hN,hR,he⟩ := hlarge ((B/c)^((p-u)⁻¹))
  have ht := Real.rpow_lt_rpow (by positivity) hN hg
  rw [Real.rpow_inv_rpow hb.le hg.ne', Real.rpow_sub hR] at ht
  exact ((div_lt_div_iff₀ hc (by positivity)).mp ht).not_ge (by linarith)

/-- Conditional reduction of the sequence-target case of Theorem B.
Both unproved analytic inputs appear explicitly in the statement. -/
theorem obstruction_of_estimates (F : X → Y) (hq : 2 < q) (hp : 4 - 4/q < p)
    (ha : SignedApproximation Y q) (htest : HasTests F p q) :
    kappaExact F ≤ oscillation F := by
  rw [obstruction_iff]
  rintro ⟨t,r,η,l,ht,hr,hη,hl,hn,hf⟩
  have hq' : 0 < q := by linarith
  obtain ⟨ε,hε,hε',hgap⟩ := gap_tolerance (Real.rpow_pos_of_pos hη q)
    (Real.rpow_lt_rpow hη.le hl hq')
  obtain ⟨A⟩ := ha ε hε
  obtain ⟨C,hC,hs⟩ := htest t r η ht hr hη hn
  have hm := A.pos
  apply exponent_contradiction (B := C * C * A.M * (2 * A.M * η ^ 2 * (1+C)))
    hp (by positivity) hgap
  intro N
  obtain ⟨R,hR',⟨T⟩⟩ := hs (max N 0)
  have hR := (le_max_right _ _).trans_lt hR'
  refine ⟨R,(le_max_left _ _).trans_lt hR',hR,?_⟩
  apply (mul_le_mul_of_nonneg_right T.order hgap.le).trans
  have hh := forced A T hq hε hε' hη hl hC hR hn hf
  rw [show 4 - 4 / q = 2 + (2 - 4 / q) by ring, Real.rpow_add hR, Real.rpow_two]
  linarith only [mul_le_mul_of_nonneg_left hh hC.le]

theorem diagonal_gap (hp : 2 < p) : 4 - 4 / p < p := by
  have hp' : 0 < p := by linarith
  rw [sub_lt_comm, lt_div_iff₀ hp']
  nlinarith [sq_pos_of_pos (sub_pos.mpr hp)]

theorem diagonal_of_estimates (F : X → Y) (hp : 2 < p)
    (ha : SignedApproximation Y p) (htest : HasTests F p p) :
    kappaExact F ≤ oscillation F ∧ ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  have h := obstruction_of_estimates F hp (diagonal_gap hp) ha htest
  exact ⟨h,no_coarse h,no_uniform h⟩

end LpCoarse
