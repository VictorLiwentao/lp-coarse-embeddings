module

public import LpCoarse.CenterGeometry

/-! One-column arrays suffice for the function-space obstruction.
The radius and image bounds here grow linearly with the scale R. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Fn
open Finset Center
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Y : Type} [MetricSpace Y] {t r η : ℝ}

theorem image_control (F : Mixed p → Y) (hr : 0 < r) (hη : 0 < η)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) (A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, ∀ x y, dist x y ≤ (2:ℝ)^j * A →
      dist (F x) (F y) ≤ (2:ℝ)^j * B := by
  obtain ⟨B,hB,h⟩ := large_scale hr hη F hn A
  refine ⟨B,hB,?_⟩
  intro j
  induction j with
  | zero => simpa using h
  | succ n ih =>
    intro x y hxy
    rw [pow_succ] at hxy ⊢
    have h1 : dist x (midpoint ℝ x y) ≤ 2^n * A := by
      rw [dist_left_midpoint]
      norm_num
      linarith
    have h2 : dist (midpoint ℝ x y) y ≤ 2^n * A := by
      rw [dist_midpoint_right]
      norm_num
      linarith
    exact (dist_triangle _ (F (midpoint ℝ x y)) _).trans (by linarith [ih _ _ h1,ih _ _ h2])

theorem diameter (hp : 0 < p.toReal) {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hst : S ≤ 2*t^2) {d : ℕ} (hd : (d : ℝ) ≤ 2 * R^p.toReal)
    (m : Fin 1 → ℕ) (g h : Cube (Grid d m)) :
    dist (array p S m g) (array p S m h) ≤ R * radius p.toReal t := by
  rw [← input_pack, ← input_pack,
    ← Real.rpow_le_rpow_iff dist_nonneg (by unfold radius; positivity) hp,
    Real.mul_rpow hR.le (by unfold radius; positivity), radius,
    Real.rpow_inv_rpow (by positivity) hp.ne',input,input,scatter_dist p hp]
  calc
    _ ≤ ∑ _a : Fin d, S ^ (p.toReal / 2) := by
      refine sum_le_sum fun a _ => ?_
      have hu := row_replace hS (0 : Fin 1) (pack g) (pack h)
        (fun l hl => (hl (Subsingleton.elim _ _)).elim) a
      rw [Nat.cast_one,div_one] at hu
      have h' := Real.rpow_le_rpow (sq_nonneg _) hu
        (show 0 ≤ p.toReal / 2 by positivity)
      rw [← Real.rpow_two, ← Real.rpow_mul dist_nonneg, show 2*(p.toReal/2) = p.toReal by ring] at h'
      exact h'
    _ = d * S ^ (p.toReal / 2) := by simp
    _ ≤ 2 * R^p.toReal * (2*t^2) ^ (p.toReal / 2) :=
      mul_le_mul hd (Real.rpow_le_rpow hS.le hst (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- The zero exponent in Test is used only to retain the geometric fields.
The needed bound on images is given separately, uniformly over all signs. -/
theorem function_tests (F : Mixed p → Y) (hp : 0 < p.toReal)
    (ht : 0 < t) (hr : 0 < r) (hη : 0 < η)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ N : ℝ, ∃ R : ℝ, N < R ∧ 1 ≤ R ∧
      ∃ T : Test F p.toReal 0 t r C R, ∀ g, dist (F (T.x g)) T.z ≤ R*B := by
  obtain ⟨B,hB,h⟩ := image_control F hr hη hn (radius p.toReal t)
  let K := cost p.toReal t r
  have hK : 0 < K := cost_pos _ ht hr
  let C := 2*K + 6
  refine ⟨B,C,hB,by unfold C; positivity,?_⟩
  intro N
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt N (by norm_num : (1:ℝ) < 2)
  let R := (2:ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let d := ⌈R ^ p.toReal⌉₊
  let n := ⌈K * R ^ 2⌉₊ + 2
  have hd : 1 ≤ (d : ℝ) := (Real.one_le_rpow hR hp.le).trans (Nat.le_ceil _)
  have hd'' : (d : ℝ) ≤ 2 * R^p.toReal := by
    have h1 := Real.one_le_rpow hR hp.le
    unfold d
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R ^ p.toReal)]
  have h2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hn₂ : 2 ≤ (n : ℝ) := by unfold n; push_cast; simp
  have hn' : 0 < (n : ℝ) := by linarith
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have hn₁ : K * R ^ 2 ≤ n := by
    unfold n
    push_cast
    linarith [Nat.le_ceil (K * R ^ 2)]
  have hn₃ : (n : ℝ) ≤ K * R ^ 2 + 3 := by
    unfold n
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ K * R ^ 2)]
  have ha : 0 < 1/(n:ℝ) := by positivity
  have ha' : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn₂
  obtain ⟨S,hS,hS',hfar⟩ := normalize_far hp hd ht ha ha'
  have hnear := normalize_near hp ht hr hR' hd'' hS hS' hn₁
  let m := fun _ : Fin 1 => n+n
  let z := F (array p S m (fun _ : Grid d m => false))
  have hm : ∀ i, 0 < m i ∧ Even (m i) ∧ n ∣ m i :=
    fun _ => ⟨by unfold m; omega,⟨n,rfl⟩,dvd_add dvd_rfl dvd_rfl⟩
  choose b hcount using fun i => template hn₀ (hm i).2.2
  refine ⟨R,hj,hR,⟨d,1,m,fun i => (hm i).2.1,b,
    1/(n:ℝ),ha,ha',hcount,?_,?_,array p S m,z,?_,?_,?_⟩,?_⟩
  · apply (Nat.le_ceil (R ^ p.toReal)).trans
    exact le_mul_of_one_le_left (by positivity) (by unfold C; linarith)
  · rw [one_div, div_inv_eq_mul]
    unfold C
    linarith
  · intro w g
    rw [← Real.rpow_le_rpow_iff dist_nonneg hr.le hp,
      near_distance p hp hS.le (by decide) (fun i => (hm i).1) b hcount]
    exact hnear
  · intro a w g
    rw [← Real.rpow_left_inj dist_nonneg ht.le hp.ne',
      far_distance p hp hS.le (by decide) (fun i => (hm i).1) b hcount]
    exact hfar
  · simp only [Real.rpow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by unfold C; linarith) h2)
  · intro g
    exact h j _ _ (diameter hp hR' hS hS' hd'' m g _)

end LpCoarse.Fn
