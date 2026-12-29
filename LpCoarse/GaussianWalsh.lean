module

public import LpCoarse.GaussianKernel
public import LpCoarse.Walsh
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The signed Walsh comparison on bounded Hilbert distances. We apply
Weierstrass approximation to the function of the Gaussian kernel.
The constant coefficient has zero change, so no centering is needed. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Kernel
open Finset Real Polynomial
open scoped RealInnerProductSpace

theorem uniform_power {q T β : ℝ} (hq : 0 < q) (hβ : 0 < β) :
    ∃ P : ℝ[X], ∀ a : ℝ, 0 ≤ a → a ≤ T →
      |P.eval (exp (-(a^2))) - a^q| ≤ β := by
  let F := fun x : ℝ => (-log x)^(q/2)
  have hf : ContinuousOn F (Set.Icc (exp (-(T^2))) 1) := by
    intro x hx
    have hx' := (exp_pos _).trans_le hx.1
    have hc : ContinuousAt (fun x : ℝ => -log x) x := (continuousAt_log hx'.ne').neg
    exact (hc.rpow_const (Or.inr (by positivity : 0 ≤ q/2))).continuousWithinAt
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn _ _ _ hf β hβ
  refine ⟨P,?_⟩
  intro a ha ht
  have hx : exp (-(a^2)) ∈ Set.Icc (exp (-(T^2))) 1 :=
    ⟨exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ ha ht 2)),
      exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
  have h := (hP _ hx).le
  unfold F at h
  rw [log_exp,neg_neg,← rpow_two,← rpow_mul ha,show 2*(q/2) = q by ring] at h
  simpa only [Real.rpow_two] using h

variable {D I W : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {z : W → Cube I} {e : D → Cube I} {C : ℝ}

def change (z : W → Cube I) (e : D → Cube I) (F : Cube I → Cube I → ℝ) : ℝ :=
  ∑ i, ∑ w, ∑ g, (F (flip g (flip (z w) (e i))) g - F (flip g (z w)) g)

theorem change_add (F G : Cube I → Cube I → ℝ) :
    change z e (fun i j => F i j + G i j) = change z e F + change z e G := by
  simp only [change,← sub_add_sub_comm,sum_add_distrib]

theorem change_mul (a : ℝ) (F : Cube I → Cube I → ℝ) :
    change z e (fun i j => a * F i j) = a * change z e F := by
  simp only [change,mul_sum,mul_sub]

def kernel (f : Cube I → H) (n : ℕ) (i j : Cube I) :=
  exp (-(dist (f i) (f j)^2)) ^ n

theorem kernel_change (hC : 0 < C)
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    (f : Cube I → H) (n : ℕ) :
    |change z e (kernel f n)| ≤ C * (Fintype.card W * Fintype.card (Cube I) : ℝ) := by
  obtain ⟨V,hV⟩ := gaussian_vectors f (by positivity : 0 ≤ (n:ℝ))
  have he (i j : Cube I) : ‖V i - V j‖^2 = 2 * (1-kernel f n i j) := by
    rw [hV,kernel,← Real.exp_nat_mul,neg_mul,mul_neg]
  have hw := walsh (innerₗ (EuclideanSpace ℝ (Cube I))) 1 (fun v => by simp) V z e C hd
  have hv (w : Cube I) : energy (innerₗ (EuclideanSpace ℝ (Cube I))) V w =
      ∑ g, 2 * (1-kernel f n (flip g w) g) := by
    simp only [energy,diff,innerₗ_apply_apply,real_inner_self_eq_norm_sq,he]
  have hl (w : W) (i : D) :
      energy (innerₗ (EuclideanSpace ℝ (Cube I))) V (flip (z w) (e i)) -
      energy (innerₗ (EuclideanSpace ℝ (Cube I))) V (z w) =
      -2 * ∑ g, (kernel f n (flip g (flip (z w) (e i))) g - kernel f n (flip g (z w)) g) := by
    rw [hv,hv,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hr := sum_le_sum (s := univ) fun w _ =>
    sum_le_sum (s := univ) fun g _ => (show ‖diff V (z w) g‖ ^ 2 ≤ 2 by
      rw [diff,hV]
      linarith [exp_pos (-(n:ℝ) * dist (f (flip g (z w))) (f g)^2)])
  simp only [hl,← mul_sum,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_one] at hw
  simp only [sum_const,card_univ,nsmul_eq_mul] at hr
  unfold change
  linarith only [hw,mul_le_mul_of_nonneg_left hr hC.le]

def size (P : ℝ[X]) := 1 + ∑ n ∈ range (P.natDegree+1), |P.coeff n|

theorem size_pos (P : ℝ[X]) : 0 < size P := by
  unfold size
  positivity

theorem polynomial_change (hC : 0 < C)
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    (f : Cube I → H) (P : ℝ[X]) :
    change z e (fun i j => P.eval (exp (-(dist (f i) (f j)^2)))) ≤
      (Fintype.card W : ℝ) * Fintype.card (Cube I) * (C * size P) := by
  let M := C * (Fintype.card W * Fintype.card (Cube I) : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hh (s : Finset ℕ) :
      |change z e (fun i j => ∑ n ∈ s, P.coeff n * kernel f n i j)| ≤
        (∑ n ∈ s, |P.coeff n|) * M := by
    induction s using Finset.induction_on with
    | empty => simp [change]
    | @insert n s hn ih =>
      simp only [sum_insert hn]
      rw [change_add,change_mul,add_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (kernel_change hC hd f n) (abs_nonneg _)) ih
  simp_rw [Polynomial.eval_eq_sum_range]
  apply (le_abs_self _).trans
  apply (hh (range (P.natDegree+1))).trans
  unfold size
  change _ * M ≤ _
  unfold M at hm ⊢
  linarith only [hm]

end LpCoarse.Kernel
