module
public import LpCoarse.FunctionBound

/-! Common-pair gain estimates for the two summands. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Pair
open Finset Fn
open scoped ENNReal

variable {D I W Y : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
    [MetricSpace Y] {z : W → Cube I} {e : D → Cube I} {C K R ε η l B q M u : ℝ}

def gain (z : W → Cube I) (e : D → Cube I) (ε q : ℝ) (f : Cube I → Y) :=
  ∑ i, ∑ w, ∑ g, ((1-ε)*dist (f (flip g (flip (z w) (e i)))) (f g)^q -
    (1+ε)*dist (f (flip g (z w))) (f g)^q)

theorem seq_gain (hC : 0 < C) (hR : 0 < R)
    (hq : 2 < q) (hη : 0 < η)
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    (A : Approx Y q ε) (f : Cube I → Y) (y : Y)
    (hm : (∑ g, dist (f g) y ^ q) ≤ Fintype.card (Cube I) * (M * R^2))
    (hn : ∀ w g, dist (f (flip g (z w))) (f g) ≤ η) :
    gain z e ε q f ≤
    (Fintype.card W : ℝ) * Fintype.card (Cube I) *
      (C * (A.M * (2*A.M*η^2*(1+M))) * R^(2-4/q)) := by
  let V := A.Φ y ∘ f
  have hw := walsh A.B A.M A.bound V z e C hd
  have hb := moment_bound (fun g => dist (f g) y) (fun _ => dist_nonneg) hq hR hm
  have hu := sum_le_sum (s := univ) (fun w _ => diff_sum_le A f y hη _ (hn w) hb)
  have := A.pos
  refine le_trans ?_ ((le_abs_self _).trans (hw.trans ?_))
  · apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro w _
    rw [energy,energy,← sum_sub_distrib]
    apply sum_le_sum
    intro g _
    simp only [diff,V,Function.comp_apply]
    exact sub_le_sub
      (by linarith only [(abs_le.mp (A.error y (f (flip g (flip (z w) (e i)))) (f g))).1])
      (by linarith only [(abs_le.mp (A.error y (f (flip g (z w))) (f g))).2])
  · apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C*A.M)).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring

variable {s : ℝ≥0∞} [Fact (1 ≤ s)]

theorem fn_gain (hC : 0 < C) (hK : 0 < K) (hR : 1 ≤ R) (hB : 0 < B)
    (hu : s.toReal ≤ u) (f : Cube I → UnitLp s) (y : UnitLp s)
    (hh : Inequality z e (1-ε) (1+ε) (C*K*R^(u-2)) (C*K*(1/R^2))
      (fun i j => dist (f i) (f j) ^ s.toReal) (fun i => dist (f i) y ^ s.toReal))
    (hn : ∀ w g, dist (f (flip g (z w))) (f g) ≤ η)
    (hy : ∀ g, dist (f g) y ≤ R*B) :
    gain z e ε s.toReal f ≤
    (Fintype.card W : ℝ) * Fintype.card (Cube I) *
      (C * (K * (η^s.toReal + 2*B^s.toReal)) * R^(u-2)) := by
  have hU := sum_le_sum (s := (univ : Finset W)) fun w _ =>
    sum_le_sum (s := (univ : Finset (Cube I))) fun g _ =>
      cost_upper hu hR hC hK dist_nonneg dist_nonneg dist_nonneg (hn w g)
        (hy (flip g (z w))) (hy g) hB
  apply hh.trans (hU.trans_eq _)
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem combine [Nonempty W] {a b : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hq : 0 ≤ q)
    (f : Cube I → Y) (g : Cube I → UnitLp s)
    (hn : ∀ w x, dist (f (flip x (z w))) (f x) ≤ η)
    (hn' : ∀ w x, dist (g (flip x (z w))) (g x) ≤ η)
    (hf : ∀ i w x, l ≤ dist (f (flip x (flip (z w) (e i)))) (f x)^q +
      dist (g (flip x (flip (z w) (e i)))) (g x)^s.toReal)
    (h1 : gain z e ε q f ≤ (Fintype.card W : ℝ) * Fintype.card (Cube I) * a)
    (h2 : gain z e ε s.toReal g ≤ (Fintype.card W : ℝ) * Fintype.card (Cube I) * b) :
    Fintype.card D * ((1-ε)*l - (1+ε)*(η^q + η^s.toReal)) ≤ a + b := by
  let H (i : D) w x := sub_le_sub
    (mul_le_mul_of_nonneg_left (hf i w x) (sub_nonneg.mpr hε'.le))
    (mul_le_mul_of_nonneg_left (add_le_add
      (Real.rpow_le_rpow dist_nonneg (hn w x) hq)
      (Real.rpow_le_rpow dist_nonneg (hn' w x) (show 0 ≤ s.toReal from ENNReal.toReal_nonneg)))
        (by positivity : 0 ≤ 1+ε))
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun w _ => sum_le_sum (s := univ) fun x _ => H i w x
  simp only [mul_add,← sub_add_sub_comm,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card W : ℝ) * Fintype.card (Cube I))
  convert h.trans (add_le_add h1 h2) using 1 <;> ring

end LpCoarse.Pair
