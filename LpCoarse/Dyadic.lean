module

public import LpCoarse.Layer
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A geometric majorant on the dyadic scales and the exact partition of unity. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Signed
open Finset

def scale (i : ℤ) := (2:ℝ)^i

theorem scale_pos (i : ℤ) : 0 < scale i := by unfold scale; positivity

theorem scale_next (i : ℤ) : scale (i+1) = scale i * 2 := by
  simp [scale,zpow_add₀]

theorem scale_mono {i j : ℤ} (h : i ≤ j) : scale i ≤ scale j :=
  zpow_le_zpow_right₀ (by norm_num) h

def geo (p : ℝ) := (1 - ((2:ℝ)^p)⁻¹)⁻¹

theorem geo_pos {p : ℝ} (hp : 0 < p) : 0 < geo p :=
  inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp)))

def cutoff (p X : ℝ) (i : ℤ) := if scale i ≤ X then (scale i)^p else 0

theorem cutoff_sum {p X : ℝ} (hp : 0 < p) (hX : 0 ≤ X) :
    ∃ S : ℝ, HasSum (cutoff p X) S ∧ S ≤ X^p * geo p := by
  rcases eq_or_lt_of_le hX with h|h
  · subst X
    have he : cutoff p 0 = fun _ => 0 := by
      ext i
      simp [cutoff,not_le.mpr (scale_pos i)]
    rw [he,Real.zero_rpow hp.ne',zero_mul]
    exact ⟨0,hasSum_zero,le_rfl⟩
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow h (by norm_num : (1:ℝ) < 2)
  change scale m ≤ X at hm
  change X < scale (m+1) at hm'
  refine ⟨(scale m)^p * geo p,?_,
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (scale_pos _).le hm hp.le) (geo_pos hp).le⟩
  let f : ℕ → ℤ := fun n => m - n
  have hi : Function.Injective f := by intro a b he; unfold f at he; omega
  have hoff : ∀ i ∉ Set.range f, cutoff p X i = 0 := by
    intro i hi'
    have hm'' : m+1 ≤ i := by
      by_contra! hh
      apply hi'
      exact ⟨(m-i).toNat, by unfold f; omega⟩
    exact ite_eq_right ((hm'.trans_le (scale_mono hm'')).not_ge)
  rw [← hi.hasSum_iff hoff]
  have he : cutoff p X ∘ f = fun n => scale m ^ p * ((2:ℝ)^p)⁻¹ ^ n := by
    ext n
    have hh : f n ≤ m := by unfold f; omega
    rw [Function.comp_apply,cutoff,ite_eq_left ((scale_mono hh).trans hm)]
    unfold scale f
    rw [← Real.rpow_zpow_comm (by norm_num), zpow_sub₀ (by positivity), zpow_natCast,
      ← Real.rpow_zpow_comm (by norm_num),inv_pow,div_eq_mul_inv]
  rw [he]
  exact (hasSum_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp))).mul_left _

theorem kernel_sum {q : ℝ} (hq : 0 < q) (x : ℝ) :
    HasSum (fun i => scale i ^ q * kernel q (x / scale i)) (|x|^q) := by
  have he : ∀ i, scale i ^ q * kernel q (x / scale i) =
      |x|^q * tent (|x| / scale i) := by
    intro i
    have hr := scale_pos i
    rw [kernel,abs_div,abs_of_pos hr,← mul_assoc,← Real.mul_rpow hr.le (by positivity),
      mul_div_cancel₀ _ hr.ne']
  rcases eq_or_lt_of_le (abs_nonneg x) with hx|hx
  · simp_rw [he,← hx,Real.zero_rpow hq.ne',zero_mul]
    exact hasSum_zero
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ) < 2)
  change scale m ≤ |x| at hm
  change |x| < scale (m+1) at hm'
  have hoff : ∀ i ∉ ({m,m+1} : Finset ℤ), scale i ^ q * kernel q (x / scale i) = 0 := by
    intro i hi
    have hr := scale_pos i
    simp only [mem_insert,mem_singleton,not_or] at hi
    rcases lt_or_ge i m with h|h
    · have ht := (scale_mono (show i+1 ≤ m by omega)).trans hm
      rw [scale_next] at ht
      have hh : 2 ≤ |x / scale i| := by
        rw [abs_div,abs_of_pos hr,le_div_iff₀ hr]
        linarith
      rw [kernel_large hh,mul_zero]
    · have ht := scale_mono (show m+1+1 ≤ i by omega)
      rw [scale_next] at ht
      have hh : |x / scale i| ≤ 1/2 := by
        rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
        linarith
      rw [kernel_small hh,mul_zero]
  convert (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hoff) using 1
  rw [sum_pair (by omega : m ≠ m+1),he,he,scale_next,← mul_add]
  rw [scale_next] at hm'
  have hr := scale_pos m
  have hu : 1 ≤ |x| / scale m := by rw [le_div_iff₀ hr]; linarith
  have hu' : |x| / scale m ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  rw [← div_div]
  unfold tent
  rw [min_eq_right (by linarith),max_eq_right (by linarith),
      min_eq_left (by linarith),max_eq_right (by linarith)]
  ring

end LpCoarse.Signed
