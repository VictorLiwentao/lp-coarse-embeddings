module

public import LpCoarse.FunctionTests
public import LpCoarse.IntegralWalsh
public import LpCoarse.MixedIsometry

/-! The scalar estimate on the sign cube implies Theorem B(ii).
Integrating the estimate only uses ordinary Lq costs, so no pointwise
bound on any chosen representatives of the images is assumed. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Fn
open MeasureTheory Finset
open scoped ENNReal

def ScalarBound (q u : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ {D I W : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
      {z : W → Cube I} {e : D → Cube I} {C R : ℝ}, 0 < C → 1 ≤ R →
      (∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s)) →
      ∀ (f : Cube I → ℝ) (y : ℝ),
      Inequality z e (1-ε) (1+ε) (C*K*R^(u-2)) (C*K*(1/R^2))
        (fun i j => dist (f i) (f j) ^ q) (fun i => dist (f i) y ^ q)

theorem scalar_high {q : ℝ} (hq : 2 < q) : ScalarBound q q := by
  intro ε hε
  obtain ⟨A⟩ := scalar_signed hq ε hε
  have := A.pos
  refine ⟨2*A.M^2,by positivity,?_⟩
  intro D I W _ _ _ _ z e C R hC hR hd f y
  exact walsh_high hq (zero_lt_one.trans_le hR) hC.le hd A f y

variable {q : ℝ≥0∞} [hq1 : Fact (1 ≤ q)] [hqf : Fact (q ≠ ∞)]
  {u : ℝ}

theorem dist_cost (f g : UnitLp q) :
    Has (volume.restrict (Set.Icc (0:ℝ) 1)) (fun t => dist (f t) (g t)^q.toReal)
      (dist f g ^ q.toReal) := by
  have h0 := (zero_lt_one.trans_le hq1.out).ne'
  have hh := (Lp.memLp (f-g)).integrable_norm_rpow h0 hqf.out
  have he : (fun x => ‖((f-g : UnitLp q) x)‖ ^ q.toReal) =ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)]
      (fun t => dist (f t) (g t) ^ q.toReal) := by
    filter_upwards [Lp.coeFn_sub f g] with t ht
    simp only [ht,Pi.sub_apply,dist_eq_norm]
  refine ⟨hh.congr he,?_⟩
  rw [← integral_congr_ae he,dist_eq_norm,Lp.norm_def,toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal h0 hqf.out (Lp.aestronglyMeasurable (f-g)),
    Real.rpow_inv_rpow (by positivity) (ENNReal.toReal_pos h0 hqf.out).ne']

variable {D I W : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
    {z : W → Cube I} {e : D → Cube I} {C K R ε η l B : ℝ}

theorem lift_cost {a b c d : ℝ}
    (hs : ∀ (f : Cube I → ℝ) (y : ℝ), Inequality z e a b c d
      (fun i j => dist (f i) (f j) ^ q.toReal) (fun i => dist (f i) y ^ q.toReal))
    (f : Cube I → UnitLp q) (y : UnitLp q) :
    Inequality z e a b c d
      (fun i j => dist (f i) (f j) ^ q.toReal) (fun i => dist (f i) y ^ q.toReal) :=
  integrate (P := fun t i j => dist (f i t) (f j t)^q.toReal)
    (u := fun t i => dist (f i t) (y t)^q.toReal)
    (fun t => hs (fun i => f i t) (y t)) (fun _ _ => dist_cost _ _) (fun _ => dist_cost _ _)

omit hq1 hqf in
lemma cost_upper {a b c : ℝ} (hu : q.toReal ≤ u)
    (hR : 1 ≤ R) (hC : 0 < C) (hK : 0 < K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : a ≤ η)
    (he : b ≤ R*B) (hf : c ≤ R*B) (hB : 0 < B) :
    C*K*R^(u-2) * a^q.toReal + C*K*(1/R^2) * (b^q.toReal + c^q.toReal) ≤
    C*K*R^(u-2) * (η^q.toReal + 2*B^q.toReal) := by
  have hr := zero_lt_one.trans_le hR
  have h1 (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ R*B) :
      1/R^2 * x^q.toReal ≤ R^(u-2) * B^q.toReal := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hy (show 0 ≤ q.toReal from ENNReal.toReal_nonneg))
      (by positivity : 0 ≤ 1/R^2)).trans
    rw [Real.mul_rpow hr.le hB.le,← mul_assoc,Real.rpow_sub hr,Real.rpow_two,one_div,
      inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hR hu) (sq_nonneg _)) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hd (show 0 ≤ q.toReal from ENNReal.toReal_nonneg))
    (by positivity : 0 ≤ R^(u-2))
  have hh := add_le_add h2 (add_le_add (h1 b hb he) (h1 c hc hf))
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*K)]

omit hqf in
theorem count [Nonempty W] (hε : 0 < ε) (hε' : ε < 1)
    (hC : 0 < C) (hK : 0 < K) (hR : 1 ≤ R) (hB : 0 < B)
    (hl : 0 ≤ l) (hu : q.toReal ≤ u) (f : Cube I → UnitLp q) (y : UnitLp q)
    (hh : Inequality z e (1-ε) (1+ε) (C*K*R^(u-2)) (C*K*(1/R^2))
      (fun i j => dist (f i) (f j) ^ q.toReal) (fun i => dist (f i) y ^ q.toReal))
    (hn : ∀ w g, dist (f (flip g (z w))) (f g) ≤ η)
    (hf : ∀ i w g, l ≤ dist (f (flip g (flip (z w) (e i)))) (f g))
    (hy : ∀ g, dist (f g) y ≤ R*B) :
    Fintype.card D * ((1-ε)*l^q.toReal - (1+ε)*η^q.toReal) ≤
      C*K*R^(u-2) * (η^q.toReal + 2*B^q.toReal) := by
  have hL := sum_le_sum (s := (univ : Finset D)) fun i _ =>
    sum_le_sum (s := (univ : Finset W)) fun w _ =>
      sum_le_sum (s := (univ : Finset (Cube I))) fun g _ =>
        sub_le_sub (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hl (hf i w g) (show 0 ≤ q.toReal from ENNReal.toReal_nonneg)) (sub_nonneg.mpr hε'.le))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hn w g) (show 0 ≤ q.toReal from ENNReal.toReal_nonneg))
            (by positivity : 0 ≤ 1+ε))
  have hU := sum_le_sum (s := (univ : Finset W)) fun w _ =>
    sum_le_sum (s := (univ : Finset (Cube I))) fun g _ =>
      cost_upper hu hR hC hK dist_nonneg dist_nonneg dist_nonneg (hn w g)
        (hy (flip g (z w))) (hy g) hB
  have ht := hL.trans (hh.trans hU)
  simp only [sum_const,card_univ,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card W : ℝ) * Fintype.card (Cube I))
  convert ht using 1 <;> ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem mixed_of_scalar (hp : 2 < p.toReal) (hu : q.toReal ≤ u) (hu' : u < p.toReal)
    (hs : ScalarBound q.toReal u) (F : Mixed p → UnitLp q) :
    kappaExact F ≤ oscillation F := by
  rw [obstruction_iff]
  rintro ⟨t,r,η,l,ht,hr,hη,hl,hn,hf⟩
  have hq := ENNReal.toReal_pos (zero_lt_one.trans_le hq1.out).ne' hqf.out
  obtain ⟨ε,hε,hε',hgap⟩ := gap_tolerance (Real.rpow_pos_of_pos hη q.toReal)
    (Real.rpow_lt_rpow hη.le hl hq)
  obtain ⟨K,hK,hscalar⟩ := hs ε hε
  obtain ⟨B,C,hB,hC,hT⟩ := function_tests F (by linarith) ht hr hη hn
  apply exponent_contradiction (B := C*C*K*(η^q.toReal + 2*B^q.toReal)) hu' (by positivity) hgap
  intro N
  obtain ⟨R,hN,hR,T,hy⟩ := hT N
  have hR' := zero_lt_one.trans_le hR
  let D := Fin T.d
  let J := fun i => Fin (T.width i)
  have he : ∀ i, Even (Fintype.card (J i)) := by simpa [J] using T.even
  have hb : ∀ i, mass (T.b i) = T.α * Fintype.card (J i) := by simpa [J] using T.count
  have hd := damping (D := D) (J := J) T.b he T.α T.pos T.half hb
  have hα : 0 < 2/T.α := div_pos (by norm_num) T.pos
  have hw := lift_cost (hscalar hα hR hd) (F ∘ T.x) T.z
  have hc := count hε hε' hα hK hR hB (hη.trans hl).le hu _ _ hw
    (fun w g => hn _ _ (T.near w g)) (fun i w g => hf _ _ (T.far i w g)) hy
  simp only [D,Fintype.card_fin] at hc
  refine ⟨R,hN,hR',?_⟩
  apply (mul_le_mul_of_nonneg_right T.order hgap.le).trans
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right T.rate hK.le) (by positivity : 0 ≤ R^(u-2)))
    (by positivity : 0 ≤ η^q.toReal + 2*B^q.toReal)
  rw [show R^u = R^2 * R^(u-2) from by rw [← Real.rpow_two,← Real.rpow_add hR',add_sub_cancel]]
  linarith only [mul_le_mul_of_nonneg_left (hc.trans hm) hC.le]

end LpCoarse.Fn
