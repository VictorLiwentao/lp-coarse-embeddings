module

public import LpCoarse.Projection
public import LpCoarse.Geometry

/-!
For fixed d, k and row normalization, projection concentration is uniform
in the signs and widths of any frozen prefix. The only smallness parameter
involves the reciprocal widths of the remaining columns.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset
open scoped ENNReal

variable {d k : ℕ} {m : Fin k → ℕ} {S : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Keep g's columns of index less than j and resample the rest from x. -/
def freeze (j : ℕ) (g x : Cube (Grid d m)) : Cube (Grid d m) :=
  fun a => if a.2.1.val < j then g a else x a

def futureWeight (j : ℕ) (a : Grid d m) : ℝ :=
  if a.2.1.val < j then 0 else (m a.2.1 : ℝ)⁻¹

theorem squares_futureWeight (hm : ∀ i, 0 < m i) (j d : ℕ) :
    (∑ a : Grid d m, futureWeight j a ^ 2) =
      d * ∑ i : Fin k, if i.val < j then 0 else (m i : ℝ)⁻¹ := by
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_sigma, futureWeight]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  have hi := hm i
  by_cases h : i.val < j
  · simp [h]
  · simp [h]
    field_simp

theorem sign_pair (a : ℝ) (x y : Bool) :
    dist (a * sign true x) (a * sign true y) ^ 2 =
      if x = y then 0 else 4 * a ^ 2 := by
  rw [Real.dist_eq,sq_abs]
  cases x <;> cases y <;> norm_num [sign] <;> ring

theorem frozen_row (hS : 0 < S) (hk : 0 < k) (hm : ∀ i, 0 < m i)
    (j : ℕ) (g x y : Cube (Grid d m)) (a : Fin d) :
    dist (row S m (freeze j g x) a) (row S m (freeze j g y) a) ^ 2 ≤
      (S / k) * hamming (futureWeight j) x y := by
  have he := scatter_dist 2 (by norm_num) (address m)
    (fun i => amp S k (m i.1) * sign true (freeze j g x ⟨a,i⟩))
    (fun i => amp S k (m i.1) * sign true (freeze j g y ⟨a,i⟩))
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,sign_pair] at he
  apply he.le.trans
  conv_rhs => rw [hamming,Fintype.sum_sigma,mul_sum]
  apply le_trans _ (single_le_sum (f := fun b : Fin d =>
    (S / k) * ∑ i : (Σ i, Fin (m i)),
      if x ⟨b,i⟩ = y ⟨b,i⟩ then 0 else futureWeight j ⟨b,i⟩)
    (fun b _ => by
      apply mul_nonneg (by positivity)
      apply sum_nonneg
      intro i _
      unfold futureWeight
      split_ifs <;> positivity) (mem_univ a))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [freeze,futureWeight]
  by_cases ht : i.1.val < j
  · simp [ht]
  by_cases h : x ⟨a,i⟩ = y ⟨a,i⟩
  · simp [ht,h]
  simp only [ht,h,ite_false,amp,Real.sq_sqrt (by positivity : 0 ≤ S / (4*k*m i.1))]
  have hi := hm i.1
  apply le_of_eq
  field_simp

theorem frozen_distance (hp : 0 < p.toReal) (hS : 0 < S) (hk : 0 < k)
    (hm : ∀ i, 0 < m i) (j : ℕ) (g x y : Cube (Grid d m)) {δ : ℝ}
    (hh : hamming (futureWeight j) x y ≤ δ) :
    dist (array p S m (freeze j g x)) (array p S m (freeze j g y)) ^ p.toReal ≤
      d * (S / k * δ) ^ (p.toReal / 2) := by
  rw [array,array,scatter_dist p hp]
  have he : (d:ℝ) * (S / k * δ) ^ (p.toReal / 2) =
      ∑ _ : Fin d, (S / k * δ) ^ (p.toReal / 2) := by simp
  rw [he]
  apply sum_le_sum
  intro a _
  have h := (frozen_row hS hk hm j g x y a).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))
  have h' := Real.rpow_le_rpow (sq_nonneg _) h (by positivity : 0 ≤ p.toReal / 2)
  rw [← Real.rpow_two, ← Real.rpow_mul dist_nonneg, show 2 * (p.toReal/2) = p.toReal by ring] at h'
  exact h'

/-- The fixed-projection moment estimate, around the mean at the actual
widths. Resampling uses a full sign cube. Its inactive coordinates have
weight zero and simply repeat each outcome the same number of times. -/
theorem future_moment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {q η r : ℝ} (hq : 1 ≤ q) (hη : 0 < η) (hr : 0 < r)
    (hp : 0 < p.toReal) (hd : 0 < d) (hk : 0 < k) (hS : 0 < S)
    (F : Mixed p → V) (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (K : Set V) (hK : IsCompact K) (h0 : K.Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (j : ℕ) (m : Fin k → ℕ), (∀ i, 0 < m i) →
      (d : ℝ) * (∑ i : Fin k, if i.val < j then 0 else (m i : ℝ)⁻¹) ≤ ρ →
      (∀ g : Cube (Grid d m), F (array p S m g) ∈ K) →
      ∀ g : Cube (Grid d m),
        let f := fun x => F (array p S m (freeze j g x))
        (∑ x, dist (f x) (average f) ^ q) ≤
          Fintype.card (Cube (Grid d m)) * (2^q * (2 * ((2*η)^q + 1))) := by
  let δ := (k / S) * ((r^p.toReal / d)^((p.toReal/2)⁻¹))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (d:ℝ) * (S / k * δ) ^ (p.toReal / 2) = r^p.toReal := by
    have hu : S / k * δ = (r^p.toReal / d)^((p.toReal/2)⁻¹) := by
      unfold δ
      field_simp
    rw [hu, Real.rpow_inv_rpow (by positivity) (by positivity)]
    field_simp
  obtain ⟨ρ,hρ,h⟩ := compact_projection hq hη hδ K hK h0
  refine ⟨ρ,hρ,?_⟩
  intro j m hm hw hf g
  have hc : ∀ i : Grid d m, 0 ≤ futureWeight j i := by
    intro i
    unfold futureWeight
    split <;> positivity
  apply h _ _ hc (by rwa [squares_futureWeight hm]) _ (fun x => hf _)
  intro x y hxy
  apply hn
  rw [← Real.rpow_le_rpow_iff dist_nonneg hr.le hp]
  exact (frozen_distance hp hS hk hm j g x y hxy).trans he.le

end LpCoarse
