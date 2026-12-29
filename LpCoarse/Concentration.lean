module

public import LpCoarse.Walsh

/-!
An independent part of the successive-block argument. The Poincaré inequality
on a sign cube yields the variance estimate for a function vanishing on
a set of density θ. No asymptotic hypothesis or independence axiom is used.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

def bit (i : I) : Cube I := fun j => decide (j = i)

theorem χ_bit (s : Cube I) (i : I) : χ s (bit i) = sign (s i) true := by
  unfold χ
  rw [prod_eq_single i]
  · simp [bit]
  · intro j _ h
    simp [sign, bit, h]
  · simp

theorem bit_sum (s : Cube I) (i : I) (hi : s i = true) :
    4 ≤ ∑ j, 2 * (1 - χ s (bit j)) := by
  have h : ∀ j, 0 ≤ 2 * (1 - χ s (bit j)) := by
    intro j
    apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr ((le_abs_self _).trans_eq (χ_abs _ _))
  have he := sum_le_sum_of_subset_of_nonneg
    (singleton_subset_iff.mpr (mem_univ i)) (fun j _ _ => h j)
  norm_num [χ_bit,hi,sign] at he ⊢
  exact he

/-- Poincaré inequality, with both sides multiplied by the size of the cube. -/
theorem poincare (f : Cube I → ℝ) (hf : ∑ x, f x = 0) :
    4 * (∑ x, f x ^ 2) ≤ ∑ i, ∑ x, diff f (bit i) x ^ 2 := by
  let B := innerₗ ℝ
  have hB : ∀ x, B x x = x^2 := by intro x; simp [B, sq_abs]
  have hP := parseval B f
  simp only [hB] at hP
  have hn : 0 < (Fintype.card (Cube I) : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [mul_left_comm, ← hP]
  have he : ∀ i, (Fintype.card (Cube I) : ℝ) * (∑ x, diff f (bit i) x ^ 2) =
      ∑ s, 2 * (1 - χ s (bit i)) * (coeff f s)^2 := by
    intro i
    simpa only [energy,hB] using spectral B f (bit i)
  rw [mul_sum, mul_sum]
  simp_rw [he]
  rw [sum_comm (f := fun i s => 2 * (1 - χ s (bit i)) * coeff f s ^ 2)]
  apply sum_le_sum
  intro s _
  rw [← sum_mul]
  by_cases hs : ∃ i, s i = true
  · obtain ⟨i,hi⟩ := hs
    exact mul_le_mul_of_nonneg_right (bit_sum s i hi) (sq_nonneg _)
  · push Not at hs
    have hzero : coeff f s = 0 := by simp [coeff,χ,sign,hs,hf]
    simp [hzero]

def mean (f : Cube I → ℝ) := (∑ x, f x) / Fintype.card (Cube I)

/-- Variance sandwich for a real observable vanishing on a positive-density
set. For the distance-to-set observable the cᵢ are Hamming weights. -/
theorem concentration (f : Cube I → ℝ) (E : Finset (Cube I))
    (θ : ℝ) (hd : θ * Fintype.card (Cube I) ≤ E.card)
    (hz : ∀ x ∈ E, f x = 0) (c : I → ℝ) (hc : ∀ i x, |diff f (bit i) x| ≤ c i) :
    θ * mean f ^ 2 ≤ (∑ i, c i ^ 2) / 4 := by
  let u := fun x => f x - mean f
  have hp : 0 < (Fintype.card (Cube I) : ℝ) := by positivity
  have hu : ∑ x, u x = 0 := by
    simp only [u, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, mean]
    rw [mul_div_cancel₀ _ hp.ne', sub_self]
  have hl : (E.card : ℝ) * mean f ^ 2 ≤ ∑ x, u x ^ 2 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun x _ _ => sq_nonneg (u x)))
    apply le_of_eq
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x hx
    simp [u,hz x hx]
  have hh : ∀ i x, diff u (bit i) x ^ 2 ≤ c i ^ 2 := by
    intro i x
    have he : diff u (bit i) x = diff f (bit i) x := by simp [diff,u]
    rw [he, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc i x) 2
  have hh' := (poincare u hu).trans (sum_le_sum fun i _ =>
    sum_le_sum fun x _ => hh i x)
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hh'
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh', (mul_le_mul_of_nonneg_right hd (sq_nonneg (mean f))).trans hl]

def hamming (c : I → ℝ) (x y : Cube I) : ℝ :=
  ∑ i, if x i = y i then 0 else c i

def toSet (c : I → ℝ) (E : Finset (Cube I)) (hE : E.Nonempty) (x : Cube I) : ℝ :=
  E.inf' hE (hamming c x)

theorem hamming_concentration (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (E : Finset (Cube I)) (hE : E.Nonempty)
    (θ : ℝ) (hd : θ * Fintype.card (Cube I) ≤ E.card) :
    θ * mean (toSet c E hE) ^ 2 ≤ (∑ i, c i ^ 2) / 4 := by
  have hstep : ∀ i x, toSet c E hE (flip x (bit i)) ≤ toSet c E hE x + c i := by
    intro i x
    obtain ⟨y,hy,he⟩ := exists_mem_eq_inf' hE (hamming c x)
    unfold toSet
    rw [he]
    apply (inf'_le _ hy).trans
    have hsum : (∑ j, if j = i then c j else 0) = c i := by simp
    rw [← hsum, hamming, hamming, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases h : j = i
    · subst j
      simp only [ite_true, flip, bit, decide_true]
      cases x i <;> cases y i <;> simp [add_nonneg (hc i) (hc i)]
    · simp [flip,bit,h]
  apply concentration _ E _ hd
  · intro x hx
    apply le_antisymm
    · exact (inf'_le (hamming c x) hx).trans (by simp [hamming])
    · apply le_inf'
      intro y _
      apply sum_nonneg
      intro i _
      split
      · exact le_rfl
      · exact hc i
  · intro i x
    rw [diff, abs_sub_le_iff]
    have he : flip (flip x (bit i)) (bit i) = x := (shift (bit i)).left_inv x
    have hs := hstep i (flip x (bit i))
    rw [he] at hs
    constructor <;> linarith [hstep i x]

end LpCoarse
