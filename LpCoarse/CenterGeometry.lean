module

public import LpCoarse.CenterTower
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Replacement of an entire column

The input distance bound holds also when the two widths differ. It is
independent of the row and column counts under the given scale conditions.
-/

@[expose] public section
noncomputable section

namespace LpCoarse.Center
open Finset Filter
open scoped ENNReal Topology

variable {d k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Turn an actual sign cube into a point of the common state space. -/
def pack {m : Fin k → ℕ} (g : Cube (Grid d m)) : State d k :=
  fun i => ⟨m i,fun a j => g ⟨a,i,j⟩⟩

def addressOne (i : Fin k) (w : ℕ) : Fin w ↪ ℕ where
  toFun j := Nat.pair i.val j.val
  inj' := by
    intro l r e
    have h := congrArg Nat.unpair e
    simp only [Nat.unpair_pair, Prod.mk.injEq] at h
    exact Fin.ext h.2

def vector (S : ℝ) (i : Fin k) (c : Column d) (a : Fin d) : SeqSpace 2 :=
  scatter 2 (addressOne i c.1) (fun j => amp S k c.1 * sign true (c.2 a j))

def input (p : ℝ≥0∞) (S : ℝ) (x : State d k) : Mixed p :=
  scatter p Fin.valEmbedding (fun a => ∑ i, vector S i (x i) a)

omit [Fact (1 ≤ p)] in
theorem input_pack {m : Fin k → ℕ} (S : ℝ) (g : Cube (Grid d m)) :
    input p S (pack g) = array p S m g := by
  unfold input array
  congr 1
  funext a
  unfold row scatter
  rw [Fintype.sum_sigma]
  rfl

lemma vector_norm {S : ℝ} (hS : 0 < S) (i : Fin k) (c : Column d) (a : Fin d) :
    ‖vector S i c a‖ ≤ Real.sqrt (S / (4 * k)) := by
  have h := scatter_dist 2 (by norm_num) (addressOne i c.1)
    (fun j => amp S k c.1 * sign true (c.2 a j)) (fun _ => (0:ℝ))
  have hz : scatter 2 (addressOne i c.1) (fun _ => (0:ℝ)) = 0 := by simp [scatter]
  have he (j : Fin c.1) : sign true (c.2 a j)^2 = 1 := by
    cases c.2 a j <;> norm_num [sign]
  rw [hz,dist_zero_right] at h
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,dist_zero_right,Real.norm_eq_abs,
    sq_abs,mul_pow,he,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine h.le.trans ?_
  rw [amp, Real.sq_sqrt (by positivity)]
  by_cases hw : c.1 = 0
  · rw [hw, Nat.cast_zero,zero_mul]
    positivity
  · have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    apply le_of_eq
    field_simp

lemma row_replace {S : ℝ} (hS : 0 < S) (i : Fin k) (x y : State d k)
    (h : Same i x y) (a : Fin d) :
    dist (∑ l, vector S l (x l) a) (∑ l, vector S l (y l) a) ^ 2 ≤ S / k := by
  rw [dist_eq_norm, ← sum_sub_distrib, sum_eq_single_of_mem i (mem_univ _)]
  · have u := (norm_sub_le (vector S i (x i) a) (vector S i (y i) a)).trans
      (add_le_add (vector_norm hS i (x i) a) (vector_norm hS i (y i) a))
    refine (pow_le_pow_left₀ (norm_nonneg _) u 2).trans (le_of_eq ?_)
    rw [← two_mul, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  · intro l _ hl
    rw [h l hl, sub_self]

def radius (p t : ℝ) : ℝ := (2 * (2 * t^2) ^ (p/2)) ^ p⁻¹

lemma input_replace (hp : 0 < p.toReal) {R S t : ℝ} (hR : 1 ≤ R)
    (hS : 0 < S) (hst : S ≤ 2*t^2) (hd : (d : ℝ) ≤ 2 * R^p.toReal)
    (hk : R^2 ≤ (k : ℝ)) (i : Fin k) (x y : State d k) (h : Same i x y) :
    dist (input p S x) (input p S y) ≤ radius p.toReal t := by
  have rp : 0 < R := by linarith
  rw [← Real.rpow_le_rpow_iff dist_nonneg (by unfold radius; positivity) hp,
    radius,Real.rpow_inv_rpow (by positivity) hp.ne',input,input,scatter_dist p hp]
  calc
    _ ≤ ∑ _a : Fin d, (S / k) ^ (p.toReal / 2) := by
      refine sum_le_sum fun a _ => ?_
      have h' := Real.rpow_le_rpow (sq_nonneg _) (row_replace hS i x y h a)
        (show 0 ≤ p.toReal / 2 by positivity)
      rw [← Real.rpow_two, ← Real.rpow_mul dist_nonneg, show 2*(p.toReal/2) = p.toReal by ring] at h'
      exact h'
    _ = d * (S / k) ^ (p.toReal / 2) := by simp
    _ ≤ 2 * R^p.toReal * ((2*t^2) / R^2) ^ (p.toReal / 2) := by
      exact mul_le_mul hd (Real.rpow_le_rpow (by positivity)
        ((div_le_div_of_nonneg_right hst (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hk)) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_two R,
        ← Real.rpow_mul rp.le, show 2 * (p.toReal / 2) = p.toReal by ring]
      field_simp

lemma large_scale {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MetricSpace W] {r η : ℝ} (hr : 0 < r) (hη : 0 < η) (F : V → W)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) (R : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x y, dist x y ≤ R → dist (F x) (F y) ≤ D := by
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
  have h (n : ℕ) : ∀ x y, dist x y ≤ 2^n * r → dist (F x) (F y) ≤ 2^n * η := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      intro x y hxy
      rw [pow_succ] at hxy ⊢
      have h1 : dist x (midpoint ℝ x y) ≤ 2^n * r := by
        rw [dist_left_midpoint]
        norm_num
        linarith
      have h2 : dist (midpoint ℝ x y) y ≤ 2^n * r := by
        rw [dist_midpoint_right]
        norm_num
        linarith
      exact (dist_triangle _ (F (midpoint ℝ x y)) _).trans (by linarith [ih _ _ h1,ih _ _ h2])
  exact ⟨2^n * η,by positivity,fun x y hxy => h n x y (hxy.trans ((div_lt_iff₀ hr).mp hn').le)⟩

lemma bounded_step {f : State d k → SeqSpace q} {D : ℝ} (hf : Step f D) :
    ∃ B : ℝ, 0 ≤ B ∧ Good f k B D := by
  let z : State d k := fun _ => ⟨0, fun _ _ => false⟩
  have bound (x : State d k) : dist (f x) (f z) ≤ k * D := by
    let v (j : ℕ) : State d k := fun i => if i.val < j then x i else z i
    have he (j : ℕ) (hj : j ≤ k) : dist (f (v j)) (f z) ≤ j * D := by
      induction j with
      | zero => simp [v]
      | succ j ih =>
        have h : Same (⟨j,hj⟩ : Fin k) (v (j+1)) (v j) := by
          intro l hl
          have hv : l.val ≠ j := fun h => hl (Fin.ext h)
          unfold v
          split_ifs <;> first | rfl | omega
        rw [Nat.cast_succ]
        exact (dist_triangle _ (f (v j)) _).trans
          (by linarith [hf _ _ _ h, ih (by omega)])
    have top : v k = x := by funext i; simp [v,i.isLt]
    simpa only [top] using he k le_rfl
  refine ⟨k * D + ‖f z‖, ?_, ⟨?_,hf,?_⟩⟩
  · have := bound z
    rw [dist_self] at this
    exact add_nonneg this (norm_nonneg _)
  · intro x
    simpa only [dist_zero_right] using
      (dist_triangle (f x) (f z) 0).trans (add_le_add (bound x) le_rfl)
  · intro x y h
    rw [show x = y from funext fun i => h i i.isLt]

end LpCoarse.Center
