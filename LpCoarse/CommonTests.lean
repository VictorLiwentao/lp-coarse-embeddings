module
public import LpCoarse.FunctionBound
public import LpCoarse.CenterConstruction

/-! The same widths and rows for a sequence map and a second map. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Pair
open Finset Center
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Y Z : Type} [MetricSpace Y] [MetricSpace Z]
  {t r η q : ℝ}

theorem radius_bound (hp : 0 < p.toReal) {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hst : S ≤ 2*t^2) {d k : ℕ} (hd : (d : ℝ) ≤ 2 * R^p.toReal) (hk : 0 < k)
    (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) (g : Cube (Grid d m)) :
    dist (array p S m g) 0 ≤ R * radius p.toReal t := by
  have hrow (a : Fin d) : ‖row S m g a‖^2 ≤ S := by
    have he := scatter_dist 2 (by norm_num) (address m)
      (fun j => amp S k (m j.1) * sign true (g ⟨a,j⟩)) (fun _ => (0:ℝ))
    have hz : scatter 2 (address m) (fun _ => (0:ℝ)) = 0 := by simp [scatter]
    have hs (b : Bool) : sign true b ^ 2 = 1 := by cases b <;> norm_num [sign]
    rw [hz] at he
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,dist_zero_right,Real.norm_eq_abs,
      sq_abs,mul_pow,hs,mul_one] at he
    apply he.le.trans
    rw [Fintype.sum_sigma]
    trans ∑ _ : Fin k, S / k
    · apply sum_le_sum
      intro i _
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,amp,
        Real.sq_sqrt (by positivity : 0 ≤ S / (4*k*m i))]
      have hi := hm i
      field_simp
      linarith
    · simp
      field_simp
      norm_num
  have hz : scatter p Fin.valEmbedding (fun _ : Fin d => (0:SeqSpace 2)) = 0 := by simp [scatter]
  rw [← Real.rpow_le_rpow_iff dist_nonneg (by unfold radius; positivity) hp,
    Real.mul_rpow hR.le (by unfold radius; positivity), radius,
    Real.rpow_inv_rpow (by positivity) hp.ne',array,← hz,scatter_dist p hp]
  calc
    _ ≤ ∑ _a : Fin d, S ^ (p.toReal / 2) := by
      refine sum_le_sum fun a _ => ?_
      have h' := Real.rpow_le_rpow (sq_nonneg _) (hrow a)
        (show 0 ≤ p.toReal / 2 by positivity)
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), show 2*(p.toReal/2) = p.toReal by ring] at h'
      simpa only [dist_zero_right] using h'
    _ = d * S ^ (p.toReal / 2) := by simp
    _ ≤ 2 * R^p.toReal * (2*t^2) ^ (p.toReal / 2) :=
      mul_le_mul hd (Real.rpow_le_rpow hS.le hst (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

theorem common_tests {F : Mixed p → Y} (G : Mixed p → Z)
    (hp : 0 < p.toReal) (h : BlockEstimate F q)
    (ht : 0 < t) (hr : 0 < r) (hη : 0 < η)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (hn' : ∀ x y, dist x y ≤ r → dist (G x) (G y) ≤ η) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ N : ℝ, ∃ R : ℝ, N < R ∧ 1 ≤ R ∧
      ∃ T : Test F p.toReal q t r C R, ∀ g, dist (G (T.x g)) (G 0) ≤ R*B := by
  obtain ⟨B,hB,hc⟩ := Fn.image_control G hr hη hn' (radius p.toReal t)
  obtain ⟨A,hA,hb⟩ := h t r η ht hr hη hn
  let K := cost p.toReal t r
  have hK : 0 < K := cost_pos _ ht hr
  let C := 2*K + 6 + 2*A
  refine ⟨B,C,hB,by unfold C; positivity,?_⟩
  intro N
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt N (by norm_num : (1:ℝ) < 2)
  let R := (2:ℝ)^j
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let d := ⌈R ^ p.toReal⌉₊
  let k := ⌈R ^ 2⌉₊
  let n := ⌈K * R ^ 2⌉₊ + 2
  have hd : 1 ≤ (d : ℝ) := (Real.one_le_rpow hR hp.le).trans (Nat.le_ceil _)
  have hd' : 0 < d := by exact_mod_cast (zero_lt_one.trans_le hd)
  have hd'' : (d : ℝ) ≤ 2 * R^p.toReal := by
    have h1 := Real.one_le_rpow hR hp.le
    unfold d
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R ^ p.toReal)]
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have h2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hk' : (k : ℝ) ≤ 2 * R^2 := by
    unfold k
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ R ^ 2)]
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
  obtain ⟨m,z,hm,hM⟩ := hb R S hR hS hS' d k n hd' hd'' (Nat.le_ceil _) hn₀
  choose b hcount using fun i => template hn₀ (hm i).2.2
  refine ⟨R,hj,hR,⟨d,k,m,fun i => (hm i).2.1,b,
    1/(n:ℝ),ha,ha',hcount,?_,?_,array p S m,z,?_,?_,?_⟩,?_⟩
  · apply (Nat.le_ceil (R ^ p.toReal)).trans
    exact le_mul_of_one_le_left (by positivity) (by unfold C; linarith)
  · rw [one_div, div_inv_eq_mul]
    unfold C
    nlinarith [mul_pos hA (pow_pos hR' 2)]
  · intro w g
    rw [← Real.rpow_le_rpow_iff dist_nonneg hr.le hp,
      near_distance p hp hS.le hk (fun i => (hm i).1) b hcount]
    exact hnear
  · intro a w g
    rw [← Real.rpow_left_inj dist_nonneg ht.le hp.ne',
      far_distance p hp hS.le hk (fun i => (hm i).1) b hcount]
    exact hfar
  · apply hM.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hk' hA.le, mul_pos hK (pow_pos hR' 2)]

  · exact fun g => hc j _ _ (radius_bound hp hR' hS hS' hd'' hk m (fun i => (hm i).1) g)

end LpCoarse.Pair
