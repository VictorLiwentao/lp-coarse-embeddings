module

public import LpCoarse.Geometry

/-!
Parameter choice for the sign arrays. Here R is a free positive scale,
d = ⌈R^p⌉ and k = ⌈R²⌉. Taking a reciprocal integer as the flip fraction
suffices. The scalar S is four times the squared norm of one row.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset
open scoped ENNReal

theorem template {n m : ℕ} (hn : 0 < n) (h : n ∣ m) :
    ∃ b : Cube (Fin m), mass b = (1 / (n:ℝ)) * m := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Fin m))) (n := m / n) (by simpa using Nat.div_le_self m n)
  refine ⟨fun j => decide (j ∈ s), ?_⟩
  simp only [mass, decide_eq_true_eq, sum_boole, filter_mem_eq_inter, univ_inter, hs]
  field_simp
  exact_mod_cast Nat.div_mul_cancel h

section Scalar

variable {p d t α r R : ℝ}

theorem normalize_far (hp : 0 < p) (hd : 1 ≤ d) (ht : 0 < t)
    (ha : 0 < α) (ha' : α ≤ 1/2) :
    ∃ S : ℝ, 0 < S ∧ S ≤ 2*t^2 ∧
      (S * (1-α)) ^ (p/2) + (d-1) * (S * α) ^ (p/2) = t^p := by
  have h1 : 0 < 1-α := by linarith
  have h2 : 0 < p/2 := by positivity
  let E := (1-α)^(p/2) + (d-1)*α^(p/2)
  have h3 : 0 ≤ d-1 := by linarith
  have hE : 0 < E := by unfold E; positivity
  let S := (t^p/E)^((p/2)⁻¹)
  have hS : 0 < S := by unfold S; positivity
  have he : (S * (1-α)) ^ (p/2) + (d-1) * (S * α) ^ (p/2) = t^p := by
    rw [Real.mul_rpow hS.le h1.le, Real.mul_rpow hS.le ha.le]
    convert div_mul_cancel₀ (t^p) hE.ne' using 1
    have hs : S^(p/2) = t^p/E := Real.rpow_inv_rpow (by positivity) h2.ne'
    rw [hs]
    unfold E
    ring
  refine ⟨S,hS,?_,he⟩
  have hu : S*(1-α) ≤ t^2 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) h2,
      ← Real.rpow_two t, ← Real.rpow_mul ht.le, show 2*(p/2)=p by ring, ← he]
    exact le_add_of_nonneg_right (by positivity)
  nlinarith

def cost (p t r : ℝ) := (2 * (2 * t^2)^(p/2) / r^p)^((p/2)⁻¹)

theorem cost_pos (p : ℝ) (ht : 0 < t) (hr : 0 < r) : 0 < cost p t r := by
  unfold cost
  positivity

theorem normalize_near (hp : 0 < p) (ht : 0 < t) (hr : 0 < r) (hR : 0 < R)
    (hd : d ≤ 2 * R^p) {S n : ℝ} (hS : 0 < S) (hS' : S ≤ 2*t^2)
    (hn : cost p t r * R^2 ≤ n) :
    d * (S * (1/n))^(p/2) ≤ r^p := by
  have hc := cost_pos p ht hr
  have hk := mul_pos hc (pow_pos hR 2)
  have hn' := hk.trans_le hn
  have h2 : 0 < p/2 := by positivity
  have hs : S * (1/n) ≤ 2*t^2/(cost p t r * R^2) := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_of_nonneg_right hS' hn'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hk hn)
  apply (mul_le_mul hd (Real.rpow_le_rpow (by positivity) hs h2.le)
    (by positivity) (by positivity)).trans
  rw [Real.div_rpow (by positivity) hk.le, Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_two R, ← Real.rpow_mul hR.le, show 2 * (p/2) = p by ring,
    cost, Real.rpow_inv_rpow (by positivity) h2.ne']
  apply le_of_eq
  field_simp

end Scalar

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Y : Type*} [MetricSpace Y] {q : ℝ}

/-- The remaining block input on actual ℓp(ℓ₂) arrays. It asks only for
one tuple of widths and a center with a linear bound in the column count.
Here the widths must be even and
divisible by n. No scalar separation or approximation is assumed. -/
def BlockEstimate (F : Mixed p → Y) (q : ℝ) : Prop :=
  ∀ t r η : ℝ, 0 < t → 0 < r → 0 < η →
    (∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) →
    ∃ A : ℝ, 0 < A ∧ ∀ (R S : ℝ), 1 ≤ R → 0 < S → S ≤ 2*t^2 →
      ∀ (d k n : ℕ), 0 < d → d ≤ 2 * R^p.toReal → R^2 ≤ k → 0 < n →
        ∃ (m : Fin k → ℕ) (z : Y), (∀ i, 0 < m i ∧ Even (m i) ∧ n ∣ m i) ∧
          (∑ g : Cube (Grid d m), dist (F (array p S m g)) z ^ q) ≤
            Fintype.card (Cube (Grid d m)) * (A * k)

theorem tests_of_blocks {F : Mixed p → Y} (hp : 0 < p.toReal)
    (h : BlockEstimate F q) : HasTests F p.toReal q := by
  intro t r η ht hr hη hn
  obtain ⟨A,hA,hb⟩ := h t r η ht hr hη hn
  let K := cost p.toReal t r
  have hK : 0 < K := cost_pos _ ht hr
  let C := 2*K + 6 + 2*A
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N
  let R := max N 0 + 1
  have hR : 1 ≤ R := by unfold R; linarith [le_max_right N 0]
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
  refine ⟨R,by unfold R; linarith [le_max_left N 0],⟨⟨d,k,m,fun i => (hm i).2.1,b,
    1/(n:ℝ),ha,ha',hcount,?_,?_,array p S m,z,?_,?_,?_⟩⟩⟩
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

end LpCoarse
