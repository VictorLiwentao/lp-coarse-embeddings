module

public import LpCoarse.GaussianWalsh
public import LpCoarse.PairGain
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-! Additive error in the Hilbert summand, relative error in the sequence
summand. Both comparisons concern the same pair of signs in each term. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Kernel
open Finset Real Polynomial
open scoped ENNReal

theorem compare {x y u v a b ε β m l : ℝ}
    (he : 0 < ε) (he' : ε < 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : l ≤ x + u) (hn : y + v ≤ m) (ha : |a-u| ≤ β) (hb : |b-v| ≤ β) :
    (1-ε)*l - (1+ε)*m - 2*β ≤ ((1-ε)*x - (1+ε)*y) + (a-b) := by
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr he'.le),
    mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1+ε),mul_nonneg he.le hu,
    mul_nonneg he.le hv,(abs_le.mp ha).1,(abs_le.mp hb).2]

variable {D I W Y : Type} [Fintype D] [Fintype I] [DecidableEq I] [Fintype W]
    [MetricSpace Y] {z : W → Cube I} {e : D → Cube I}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C ε β q l m T A : ℝ}

/-- Here l and m are bounds on sums of qth powers. T only bounds
the distances in the Hilbert summand for the compared pairs. -/
theorem joint_gain [Nonempty W] (hC : 0 < C) (hε : 0 < ε) (hε' : ε < 1)
    (hd : ∀ s, |weight z s| * penalty e s ≤ C * (Fintype.card W - weight z s))
    {P : ℝ[X]} (hP : ∀ a : ℝ, 0 ≤ a → a ≤ T → |P.eval (exp (-(a^2))) - a^q| ≤ β)
    (f : Cube I → Y) (g : Cube I → H)
    (hn : ∀ w x, dist (f (flip x (z w))) (f x)^q +
      dist (g (flip x (z w))) (g x)^q ≤ m)
    (hf : ∀ i w x, l ≤ dist (f (flip x (flip (z w) (e i)))) (f x)^q +
      dist (g (flip x (flip (z w) (e i)))) (g x)^q)
    (hn' : ∀ w x, dist (g (flip x (z w))) (g x) ≤ T)
    (hf' : ∀ i w x, dist (g (flip x (flip (z w) (e i)))) (g x) ≤ T)
    (h1 : Pair.gain z e ε q f ≤ (Fintype.card W : ℝ) * Fintype.card (Cube I) * A) :
    Fintype.card D * ((1-ε)*l - (1+ε)*m - 2*β) ≤ A + C * size P := by
  have h2 := polynomial_change hC hd g P
  have h := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun w _ => sum_le_sum (s := univ) fun x _ =>
      compare hε hε' (by positivity) (by positivity) (hf i w x) (hn w x)
        (hP _ dist_nonneg (hf' i w x)) (hP _ dist_nonneg (hn' w x))
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card W : ℝ) * Fintype.card (Cube I))
  convert h.trans (add_le_add h1 h2) using 1 <;> ring

omit [InnerProductSpace ℝ H] in
theorem sum_power {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 0 < p.toReal)
    (x y : WithLp p (Y × H)) :
    dist x y ^ p.toReal = dist x.fst y.fst ^ p.toReal + dist x.snd y.snd ^ p.toReal := by
  rw [WithLp.prod_dist_eq_add hp,one_div,Real.rpow_inv_rpow (by positivity) hp.ne']

end LpCoarse.Kernel
