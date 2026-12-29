module

public import LpCoarse.Forcing
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Piecewise linear interpolation of a bounded family of vectors.
The input is flattened on a neighborhood of the origin. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Signed
open Finset
open scoped RealInnerProductSpace

def nodes (x : ℝ) : Finset ℤ := {⌊x⌋, ⌊x⌋+1}

def hat (x : ℝ) (i : ℤ) : ℝ := max (1 - |x - i|) 0

theorem hat_nonneg (x : ℝ) (i : ℤ) : 0 ≤ hat x i := le_max_right _ _

theorem nodes_dist (x : ℝ) (i : ℤ) (hi : i ∈ nodes x) : |x - i| ≤ 1 := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  simp only [nodes,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith

theorem hat_off (x : ℝ) (i : ℤ) (hi : i ∉ nodes x) : hat x i = 0 := by
  apply max_eq_right
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  simp only [nodes,mem_insert,mem_singleton,not_or] at hi
  rcases lt_or_ge i ⌊x⌋ with h|h
  · have h' : (i:ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast h
    linarith [le_abs_self (x-i)]
  · have h' : (⌊x⌋ : ℝ) + 2 ≤ i := by exact_mod_cast (show ⌊x⌋ + 2 ≤ i by omega)
    linarith [neg_le_abs (x-i)]

theorem sum_hat (x : ℝ) : ∑ i ∈ nodes x, hat x i = 1 := by
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  rw [nodes,sum_pair (by omega : ⌊x⌋ ≠ ⌊x⌋ + 1),hat,hat]
  push_cast
  rw [abs_of_nonneg (by linarith : 0 ≤ x - ⌊x⌋),
    abs_of_nonpos (by linarith : x - (⌊x⌋ + 1 : ℝ) ≤ 0),
    max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

theorem hat_lip (x y : ℝ) (i : ℤ) : |hat x i - hat y i| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left]
  simpa [abs_sub_comm y x] using abs_abs_sub_abs_le_abs_sub (y - i) (x - i)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def interp (v : ℤ → H) (x : ℝ) : H := ∑ i ∈ nodes x, hat x i • v i

theorem interp_lip {M : ℝ} (hM : 0 ≤ M) (v : ℤ → H) (hv : ∀ i, ‖v i‖ ≤ M)
    (x y : ℝ) : ‖interp v x - interp v y‖ ≤ 4 * M * |x-y| := by
  let s := nodes x ∪ nodes y
  have he : ∀ t, nodes t ⊆ s → interp v t = ∑ i ∈ s, hat t i • v i := by
    intro t ht
    apply sum_subset ht
    intro i _ hi
    rw [hat_off t i hi,zero_smul]
  rw [he x subset_union_left,he y subset_union_right,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hs : (s.card:ℝ) ≤ 4 := by
    have h := card_union_le (nodes x) (nodes y)
    have hc : ∀ u, (nodes u).card = 2 := fun u => card_pair (by omega)
    rw [hc,hc] at h
    exact_mod_cast h
  apply le_trans (b := ∑ _i ∈ s, |x-y| * M)
  · apply sum_le_sum
    intro i _
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hat_lip x y i) (hv i) (norm_nonneg _) (abs_nonneg _)
  · rw [sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ |x-y| * M)]

def flat (δ x : ℝ) := max (x-δ) (min 0 (x+δ))

theorem flat_zero {δ x : ℝ} (h : |x| ≤ δ) : flat δ x = 0 := by
  rw [flat,min_eq_left (by linarith [(abs_le.mp h).1]),
    max_eq_right (by linarith [(abs_le.mp h).2])]

theorem flat_close {δ : ℝ} (hd : 0 < δ) (x : ℝ) : |x-flat δ x| ≤ δ := by
  rw [abs_le,flat]
  constructor
  · have h := max_le (by linarith : x-δ ≤ x+δ) (min_le_right (0:ℝ) (x+δ))
    linarith
  · linarith [le_max_left (x-δ) (min 0 (x+δ))]

theorem flat_lip (δ x y : ℝ) : |flat δ x - flat δ y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le
  · simp
  · apply (abs_min_sub_min_le_max _ _ _ _).trans
    simp


theorem interp_inner (u v : ℤ → H) (x y : ℝ) (t e : ℝ)
    (h : ∀ i ∈ nodes x, ∀ j ∈ nodes y, |⟪u i,v j⟫ - t| ≤ e) :
    |⟪interp u x,interp v y⟫ - t| ≤ e := by
  have he : ⟪interp u x,interp v y⟫ - t =
      ∑ i ∈ nodes x, hat x i * ∑ j ∈ nodes y, hat y j * (⟪u i,v j⟫ - t) := by
    rw [interp, sum_inner]
    simp only [real_inner_smul_left]
    simp only [interp,inner_sum,real_inner_smul_right,
      mul_sub,sum_sub_distrib,← sum_mul,sum_hat,one_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ nodes x, hat x i * e := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hat_nonneg _ _)]
      apply mul_le_mul_of_nonneg_left _ (hat_nonneg _ _)
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j ∈ nodes y, hat y j * e := by
          apply sum_le_sum
          intro j hj
          rw [abs_mul,abs_of_nonneg (hat_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (h i hi j hj) (hat_nonneg _ _)
        _ = e := by rw [← sum_mul,sum_hat,one_mul]
    _ = e := by rw [← sum_mul,sum_hat,one_mul]

end LpCoarse.Signed
