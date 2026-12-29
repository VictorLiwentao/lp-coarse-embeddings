module

public import LpCoarse.Dyadic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Summation of the annular features in Hilbert space. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Signed
open scoped RealInnerProductSpace ENNReal

/-- We keep the two Hilbert-valued coordinates separate through both stages
of summation. Their cross inner product gives the signed quadratic form. -/
structure Model (E : Type) [NormedAddCommGroup E] (q ε : ℝ) where
  H : Type
  [norm : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  U : Bool → E → H
  zero : ∀ b, U b 0 = 0
  M : ℝ
  nonneg : 0 ≤ M
  lip : ∀ b x y, ‖U b x - U b y‖ ^ 2 ≤
    M * ‖x-y‖ ^ 2 * (‖x‖^(q-2) + ‖y‖^(q-2))
  error : ∀ x y, |(-1/2:ℝ) * ⟪U true x - U true y,U false x - U false y⟫ -
    ‖x-y‖^q| ≤ ε * ‖x-y‖^q

attribute [instance] Model.norm Model.inner

section Direct

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Direct (I H : Type) [NormedAddCommGroup H] := lp (fun _ : I => H) 2

omit [InnerProductSpace ℝ H] in
theorem direct_mem (f : I → H) (h : Summable fun i => ‖f i‖ ^ 2) :
    Memℓp (E := fun _ : I => H) f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

omit [InnerProductSpace ℝ H] in
theorem direct_norm (f g : Direct I H) :
    HasSum (fun i => ‖f i - g i‖ ^ 2) (‖f-g‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,lp.coeFn_sub,Pi.sub_apply] using
    lp.hasSum_norm (by norm_num) (f-g)

theorem direct_pair (u u' v v' : Direct I H) :
    HasSum (fun i => (-1/2:ℝ) * ⟪u i - u' i,v i - v' i⟫)
      ((-1/2:ℝ) * ⟪u - u',v - v'⟫) := by
  simpa only [lp.coeFn_sub,Pi.sub_apply] using
    (lp.hasSum_inner (𝕜 := ℝ) (u-u') (v-v')).mul_left (-1/2:ℝ)

theorem sum_abs_bound {f g : I → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) (h : ∀ i, |f i| ≤ g i) : |x| ≤ y := by
  rw [abs_le]
  exact ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hg.neg hf,
    hasSum_le (fun i => (abs_le.mp (h i)).2) hf hg⟩

end Direct

namespace Layer

variable {q e : ℝ} (A : Layer q e)

def point (b : Bool) (x : ℝ) (i : ℤ) : Space :=
  (scale i ^ (q/2)) • A.U b (x / scale i)

theorem point_zero (b : Bool) (i : ℤ) : A.point b 0 i = 0 := by
  simp [point,A.flat b 0 (by simp [A.pos.le])]

def limitScale (x y : ℝ) := max |x| |y| / A.δ

theorem limit_nonneg (x y : ℝ) : 0 ≤ A.limitScale x y :=
  div_nonneg ((abs_nonneg _).trans (le_max_left _ _)) A.pos.le

theorem point_bound (b : Bool) (x y : ℝ) (i : ℤ) :
    ‖A.point b x i - A.point b y i‖ ^ 2 ≤
      (A.L^2 * |x-y|^2) * cutoff (q-2) (A.limitScale x y) i := by
  have hr := scale_pos i
  rw [point,point,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_pow,← Real.rpow_two (scale i ^ (q/2)),← Real.rpow_mul hr.le,
    show q/2 * 2 = q by ring,cutoff]
  split
  · have hs := pow_le_pow_left₀ (norm_nonneg _) (A.lip b (x/scale i) (y/scale i)) 2
    rw [← sub_div,abs_div,abs_of_pos hr] at hs
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ scale i^q)).trans
    rw [Real.rpow_sub hr,Real.rpow_two]
    apply le_of_eq
    field_simp
  next h =>
    have ht := (div_lt_iff₀ A.pos).mp (lt_of_not_ge h)
    have hx : |x/scale i| ≤ A.δ := by
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
      linarith [le_max_left |x| |y|]
    have hy : |y/scale i| ≤ A.δ := by
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
      linarith [le_max_right |x| |y|]
    rw [A.flat _ _ hx,A.flat _ _ hy]
    simp

def vector (hq : 2 < q) (b : Bool) (x : ℝ) : Direct ℤ Space :=
  ⟨A.point b x, direct_mem _ (by
    obtain ⟨_,h,_⟩ := cutoff_sum (sub_pos.mpr hq) (A.limit_nonneg x 0)
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      _ (h.mul_left (A.L^2 * |x-0|^2)).summable
    intro i
    simpa only [point_zero,sub_zero] using A.point_bound b x 0 i)⟩

theorem vector_zero (hq : 2 < q) (b : Bool) : A.vector hq b 0 = 0 := by
  apply lp.ext
  funext i
  exact A.point_zero b i

def constant (A : Layer q e) := A.L^2 * geo (q-2) / A.δ^(q-2)

theorem constant_nonneg (hq : 2 < q) : 0 ≤ A.constant :=
  div_nonneg (mul_nonneg (sq_nonneg _) (geo_pos (sub_pos.mpr hq)).le)
    (Real.rpow_nonneg A.pos.le _)

theorem vector_lip (hq : 2 < q) (b : Bool) (x y : ℝ) :
    ‖A.vector hq b x - A.vector hq b y‖ ^ 2 ≤
      A.constant * |x-y| ^ 2 * (|x|^(q-2) + |y|^(q-2)) := by
  have hp := sub_pos.mpr hq
  obtain ⟨S,hs,hs'⟩ := cutoff_sum hp (A.limit_nonneg x y)
  have ht := hasSum_le (A.point_bound b x y)
    (direct_norm (A.vector hq b x) (A.vector hq b y)) (hs.mul_left _)
  apply (ht.trans (mul_le_mul_of_nonneg_left hs' (by positivity))).trans
  have hm : (max |x| |y|)^(q-2) ≤ |x|^(q-2) + |y|^(q-2) := by
    rcases max_choice |x| |y| with h|h
    · rw [h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [h]
      exact le_add_of_nonneg_left (by positivity)
  rw [limitScale,Real.div_rpow (by positivity) A.pos.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (A.constant_nonneg hq) (sq_nonneg _)))
  unfold constant
  apply le_of_eq
  ring

theorem point_error (x y : ℝ) (i : ℤ) :
    |(-1/2:ℝ) * ⟪A.point true x i - A.point true y i,
        A.point false x i - A.point false y i⟫ -
        scale i ^ q * kernel q ((x-y) / scale i)| ≤
      e * cutoff q (4 * |x-y|) i := by
  have hr := scale_pos i
  have hs := A.error (x/scale i) (y/scale i)
  dsimp only at hs
  rw [← sub_div] at hs
  let z := ⟪A.U true (x/scale i) - A.U true (y/scale i),
    A.U false (x/scale i) - A.U false (y/scale i)⟫
  have he : (-1/2:ℝ) * ⟪A.point true x i - A.point true y i,
      A.point false x i - A.point false y i⟫ = scale i ^ q * ((-1/2:ℝ)*z) := by
    unfold point z
    rw [← smul_sub,← smul_sub,real_inner_smul_left,real_inner_smul_right,← mul_assoc (scale i ^ (q/2)),
      ← Real.rpow_add hr,show q/2 + q/2 = q by ring]
    ring
  rw [he,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < scale i ^ q),cutoff]
  split
  · rw [mul_comm e]
    exact mul_le_mul_of_nonneg_left hs.1 (by positivity)
  next h =>
    have hx : |(x-y)/scale i| ≤ 1/4 := by
      rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
      linarith
    rw [hs.2 hx,kernel_small (by linarith : |(x-y)/scale i| ≤ 1/2)]
    simp

theorem vector_error (hq : 2 < q) (he : 0 < e) (x y : ℝ) :
    |(-1/2:ℝ) * ⟪A.vector hq true x - A.vector hq true y,
      A.vector hq false x - A.vector hq false y⟫ - |x-y|^q| ≤
      (e * (4^q * geo q)) * |x-y|^q := by
  have hp : 0 < q := by linarith
  obtain ⟨_,hs,hs'⟩ := cutoff_sum hp (by positivity : 0 ≤ 4 * |x-y|)
  have hk := kernel_sum hp (x-y)
  have hv := direct_pair (A.vector hq true x) (A.vector hq true y)
    (A.vector hq false x) (A.vector hq false y)
  apply (sum_abs_bound (hv.sub hk) (hs.mul_left e) (A.point_error x y)).trans
  apply (mul_le_mul_of_nonneg_left hs' he.le).trans
  rw [Real.mul_rpow (by positivity) (by positivity)]
  apply le_of_eq
  ring

end Layer

/-- Arbitrarily accurate scalar model, with two coordinates giving
the signed form and a uniform local Lipschitz bound. -/
theorem scalar_model {q ε : ℝ} (hq : 2 < q) (hε : 0 < ε) :
    Nonempty (Model ℝ q ε) := by
  have hp : 0 < q := by linarith
  have hc := geo_pos hp
  let e := ε / (4^q * geo q)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A⟩ := layer_exists hp he
  refine ⟨⟨Direct ℤ Space, A.vector hq,A.vector_zero hq,A.constant,A.constant_nonneg hq,?_,?_⟩⟩
  · intro b x y
    simpa only [Real.norm_eq_abs] using A.vector_lip hq b x y
  · intro x y
    have hh := A.vector_error hq he x y
    have hu : e * (4^q * geo q) = ε := div_mul_cancel₀ _ (by positivity)
    rw [hu] at hh
    simpa only [Real.norm_eq_abs] using hh

end LpCoarse.Signed
