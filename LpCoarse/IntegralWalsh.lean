module

public import LpCoarse.SignedApproximation
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A finite Walsh inequality stable under integration of the cost.
This allows both a Fourier integral in the range below two and a pointwise
argument on arbitrary real function spaces. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Fn
open Finset MeasureTheory

section
variable {A : Type*} [MeasurableSpace A] {μ : Measure A}
def Has (μ : Measure A) (f : A → ℝ) (v : ℝ) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = v

variable {f g : A → ℝ} {u v : ℝ}
lemma Has.add (hf : Has μ f u) (hg : Has μ g v) : Has μ (fun x => f x + g x) (u+v) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩
lemma Has.sub (hf : Has μ f u) (hg : Has μ g v) : Has μ (fun x => f x - g x) (u-v) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩
lemma Has.mul (a : ℝ) (hf : Has μ f u) : Has μ (fun x => a * f x) (a*u) :=
  ⟨hf.1.const_mul _, by rw [integral_const_mul,hf.2]⟩
lemma Has.sum {ι : Type*} [Fintype ι] {f : ι → A → ℝ} {v : ι → ℝ}
    (h : ∀ i, Has μ (f i) (v i)) :
    Has μ (fun x => ∑ i, f i x) (∑ i, v i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl (fun i _ => (h i).2)
lemma Has.le (hf : Has μ f u) (hg : Has μ g v) (h : ∀ x, f x ≤ g x) : u ≤ v :=
  hf.2 ▸ hg.2 ▸ integral_mono hf.1 hg.1 h
end

variable {D I W : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
  {z : W → Cube I} {e : D → Cube I} {C a b c d : ℝ}

/-- A linear inequality in a cost matrix and its centered values. -/
def Inequality (z : W → Cube I) (e : D → Cube I)
    (a b c d : ℝ) (P : Cube I → Cube I → ℝ) (u : Cube I → ℝ) :=
  (∑ i, ∑ w, ∑ g, (a * P (flip g (flip (z w) (e i))) g - b * P (flip g (z w)) g)) ≤
  ∑ w, ∑ g, (c * P (flip g (z w)) g + d * (u (flip g (z w)) + u g))

theorem integrate {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {P : A → Cube I → Cube I → ℝ} {u : A → Cube I → ℝ}
    {Q : Cube I → Cube I → ℝ} {v : Cube I → ℝ}
    (h : ∀ x, Inequality z e a b c d (P x) (u x))
    (hP : ∀ i j, Has μ (fun x => P x i j) (Q i j))
    (hu : ∀ i, Has μ (fun x => u x i) (v i)) : Inequality z e a b c d Q v := by
  have hl := Has.sum fun i => Has.sum fun w => Has.sum fun g =>
    ((hP (flip g (flip (z w) (e i))) g).mul a).sub ((hP (flip g (z w)) g).mul b)
  have hr := Has.sum fun w => Has.sum fun g =>
    ((hP (flip g (z w)) g).mul c).add (((hu (flip g (z w))).add (hu g)).mul d)
  exact hl.le hr h

theorem walsh_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    (V : Cube I → H) :
    Inequality z e 1 1 C 0 (fun i j => ‖V i - V j‖ ^ 2) (fun _ => 0) := by
  have h := walsh (innerₗ H) 1 (fun v => by simp) V z e C hd
  have he := (le_abs_self _).trans h
  simpa only [Inequality,one_mul,mul_one,zero_mul,add_zero,energy,innerₗ_apply_apply,
    real_inner_self_eq_norm_sq,diff,sum_sub_distrib,mul_sum] using he

lemma lower_power_scaled {q R x y : ℝ} (hq : 2 < q) (hR : 0 < R)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 * y^(q-2) ≤ R^(q-2) * x^q + (1/R^2) * y^q := by
  have hq' : 0 < q-2 := by linarith
  rcases le_total y (R*x) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy h hq'.le) (sq_nonneg x)).trans_eq
    rw [Real.mul_rpow hR.le hx,← Real.rpow_two,mul_left_comm,
      ← Real.rpow_add' hx (by linarith : (2:ℝ) + (q-2) ≠ 0),add_sub_cancel]
  · apply le_add_of_nonneg_of_le (by positivity)
    have ha := pow_le_pow_left₀ hx ((le_div_iff₀' hR).mpr h) 2
    apply (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hy _)).trans_eq
    rw [div_pow,div_eq_inv_mul, mul_assoc, ← Real.rpow_two y,
      ← Real.rpow_add' hy (by linarith : (2:ℝ) + (q-2) ≠ 0),add_sub_cancel,one_div]

theorem walsh_high {q R ε : ℝ} (hq : 2 < q) (hR : 0 < R) (hC : 0 ≤ C)
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    (A : Approx ℝ q ε) (f : Cube I → ℝ) (y : ℝ) :
    Inequality z e (1-ε) (1+ε) (C * (2*A.M^2) * R^(q-2)) (C * (2*A.M^2) * (1/R^2))
      (fun i j => dist (f i) (f j) ^ q) (fun i => dist (f i) y ^ q) := by
  let V := A.Φ y ∘ f
  have hw := walsh A.B A.M A.bound V z e C hd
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
  · simp only [mul_sum]
    apply sum_le_sum
    intro w _
    apply sum_le_sum
    intro g _
    have hm := A.pos
    let i := flip g (z w)
    apply (mul_le_mul_of_nonneg_left (A.lip y (f i) (f g)) (by positivity : 0 ≤ C * A.M)).trans
    have h := add_le_add
      (lower_power_scaled hq hR (dist_nonneg (x:=f i) (y:=f g)) (dist_nonneg (x:=f i) (y:=y)))
      (lower_power_scaled hq hR (dist_nonneg (x:=f i) (y:=f g)) (dist_nonneg (x:=f g) (y:=y)))
    have hh : 0 ≤ 1/R^2 * dist (f i) y^q + 1/R^2 * dist (f g) y^q := by positivity
    exact le_trans (le_of_eq (by ring)) (le_trans
      (mul_le_mul_of_nonneg_left (h.trans (le_add_of_nonneg_right hh))
        (by positivity : 0 ≤ C*A.M^2)) (le_of_eq (by dsimp [i]; ring)))

end LpCoarse.Fn
