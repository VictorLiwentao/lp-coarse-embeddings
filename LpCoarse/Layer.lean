module

public import LpCoarse.Hats

/-! A single annulus. The two families of interpolated vectors are unit
coordinate vectors and translates of a finite vector of kernel samples. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Signed
open Finset
open scoped RealInnerProductSpace

def tent (x : ℝ) := max 0 (min (2*x-1) (2-x))
def kernel (q x : ℝ) := |x|^q * tent |x|

theorem kernel_small {q x : ℝ} (h : |x| ≤ 1/2) : kernel q x = 0 := by
  have ht : 2*|x| - 1 ≤ 0 := by linarith
  rw [kernel,tent,max_eq_left ((min_le_left _ _).trans ht),mul_zero]

theorem kernel_large {q x : ℝ} (h : 2 ≤ |x|) : kernel q x = 0 := by
  rw [kernel,tent,max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)),mul_zero]

theorem modulus {q e : ℝ} (hq : 0 < q) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/16 ∧ ∀ x y : ℝ, |x-y| ≤ 4*δ →
      |kernel q x - kernel q y| ≤ e := by
  have hc : Continuous (kernel q) := by
    unfold kernel tent
    fun_prop (disch := positivity)
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc (a := (-4:ℝ)) (b := 4) |>.uniformContinuousOn_of_continuous hc.continuousOn) e he
  let δ := min (1/16) (d/8)
  have hδ : δ ≤ 1/16 := min_le_left _ _
  refine ⟨δ,by unfold δ; positivity,hδ,?_⟩
  intro x y h
  have ha := abs_le.mp h
  by_cases h' : 3 ≤ |x|
  · rw [kernel_large (by linarith : 2 ≤ |x|),
      kernel_large (by linarith [abs_sub_abs_le_abs_sub x y] : 2 ≤ |y|)]
    simpa using he.le
  have hb := abs_le.mp (le_of_not_ge h')
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hu x (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩)
    y (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩)
  rw [Real.dist_eq]
  linarith [show δ ≤ d/8 from min_le_right _ _]

abbrev Space := lp (fun _ : ℤ => ℝ) 2

def unit (i : ℤ) : Space := lp.single (E := fun _ : ℤ => ℝ) 2 i 1

theorem unit_norm (i : ℤ) : ‖unit i‖ = 1 := by
  rw [unit,lp.norm_single (by norm_num),norm_one]

theorem matrix {δ : ℝ} (hd : 0 < δ) (q : ℝ) :
    ∃ (v : ℤ → Space) (M : ℝ), 1 ≤ M ∧ (∀ j, ‖v j‖ ≤ M) ∧
      ∀ i j, ⟪unit i,v j⟫ = kernel q (δ*(i-j:ℝ)) := by
  obtain ⟨N,hN⟩ := exists_int_gt (2 / δ)
  let s := Icc (-N) N
  let f := fun h : ℤ => kernel q (δ*h)
  let v := fun j : ℤ => ∑ h ∈ s, f h • unit (h+j)
  refine ⟨v, max 1 (∑ h ∈ s, |f h|), le_max_left _ _, ?_, ?_⟩
  · intro j
    apply le_trans _ (le_max_right _ _)
    apply (norm_sum_le _ _).trans
    simp [norm_smul,unit_norm]
  intro i j
  have hu : ∀ i j : ℤ, ⟪unit i,unit j⟫ = if i = j then 1 else 0 := by
    intro a b
    rw [unit,lp.inner_single_left]
    by_cases h : a = b
    · subst b
      simp [unit]
    · rw [unit,lp.single_apply_ne _ _ _ h]
      simp [h]
  unfold v
  rw [inner_sum]
  simp only [real_inner_smul_right,hu,show ∀ h : ℤ, i = h+j ↔ h = i-j by
    intro h; omega,mul_ite,mul_one,mul_zero,sum_ite_eq']
  split
  · simp [f]
  next h =>
    symm
    apply kernel_large
    rw [abs_mul,abs_of_pos hd,mul_comm]
    apply (div_le_iff₀ hd).mp
    apply hN.le.trans
    simp only [s,mem_Icc,not_and] at h
    rw [← Int.cast_sub,← Int.cast_abs]
    exact_mod_cast (show N ≤ |i-j| by rw [le_abs]; omega)

def node (δ x : ℝ) := flat δ x / δ

theorem node_close {δ : ℝ} (hd : 0 < δ) (x : ℝ) (i : ℤ) (hi : i ∈ nodes (node δ x)) :
    |δ * i - x| ≤ 2*δ := by
  have h := mul_le_mul_of_nonneg_left (nodes_dist _ i hi) hd.le
  rw [node,← abs_of_pos hd,← abs_mul,abs_of_pos hd,mul_sub,mul_div_cancel₀ _ hd.ne'] at h
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp (flat_close hd x)]

theorem nodes_close {δ : ℝ} (hd : 0 < δ) (x y : ℝ)
    (i : ℤ) (hi : i ∈ nodes (node δ x)) (j : ℤ) (hj : j ∈ nodes (node δ y)) :
    |δ * (i-j:ℝ) - (x-y)| ≤ 4*δ := by
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (node_close hd x i hi),abs_le.mp (node_close hd y j hj)]

structure Layer (q e : ℝ) where
  U : Bool → ℝ → Space
  δ : ℝ
  L : ℝ
  pos : 0 < δ
  lip : ∀ b x y, ‖U b x - U b y‖ ≤ L * |x-y|
  flat : ∀ b x, |x| ≤ δ → U b x = 0
  error : ∀ x y, let P := (-1/2:ℝ) * ⟪U true x - U true y,U false x - U false y⟫
                 |P - kernel q (x-y)| ≤ e ∧ (|x-y| ≤ 1/4 → P = 0)

theorem layer_exists {q e : ℝ} (hq : 0 < q) (he : 0 < e) : Nonempty (Layer q e) := by
  obtain ⟨δ,hd,hd',hu⟩ := modulus hq he
  obtain ⟨v,M,hM,hv,hpair⟩ := matrix hd q
  let W : Bool → ℤ → Space := fun b => if b then unit else v
  let F := fun b x => interp (W b) (node δ x)
  have hW : ∀ b i, ‖W b i‖ ≤ M := by
    intro b i
    cases b
    · exact hv i
    · simpa [W,unit_norm] using hM
  have hshort : ∀ x y, |x-y| ≤ 1/4 → ⟪F true x,F false y⟫ = 0 := by
    intro x y h
    have hw : ∀ i ∈ nodes (node δ x), ∀ j ∈ nodes (node δ y), |⟪unit i,v j⟫ - 0| ≤ 0 := by
      intro i hi j hj
      have hz := nodes_close hd x y i hi j hj
      have hh : |δ*(i-j:ℝ)| ≤ 1/2 := by
        linarith [abs_sub_abs_le_abs_sub (δ*(i-j:ℝ)) (x-y)]
      rw [hpair,kernel_small hh]
      simp
    have hh := interp_inner unit v _ _ _ _ hw
    rw [sub_zero,abs_nonpos_iff] at hh
    exact hh
  have hlong : ∀ x y, |⟪F true x,F false y⟫ - kernel q (x-y)| ≤ e := by
    intro x y
    apply interp_inner unit v
    intro i hi j hj
    rw [hpair]
    exact hu _ _ (nodes_close hd x y i hi j hj)
  refine ⟨⟨fun b x => F b x - F b 0,δ,4*M/δ,hd,?_,?_,?_⟩⟩
  · intro b x y
    rw [sub_sub_sub_cancel_right]
    have hM' : 0 ≤ M := by linarith
    apply (interp_lip hM' _ (hW b) _ _).trans
    rw [node,node,← sub_div,abs_div,abs_of_pos hd,← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (flat_lip δ x y) (by positivity)) hd.le
  · intro b x hx
    simp [F,node,flat_zero hx,flat_zero (by simp [hd.le] : |(0:ℝ)| ≤ δ)]
  · intro x y
    simp only [sub_sub_sub_cancel_right,inner_sub_left,inner_sub_right,
      hshort x x (by norm_num),hshort y y (by norm_num)]
    constructor
    · have h1 := abs_le.mp (hlong x y)
      have h2 := abs_le.mp (hlong y x)
      have hsymm : kernel q (y-x) = kernel q (x-y) := by simp [kernel,abs_sub_comm y x]
      rw [hsymm] at h2
      rw [abs_le]
      constructor <;> linarith
    · intro h
      rw [hshort x y h,hshort y x (by rwa [abs_sub_comm])]
      ring

end LpCoarse.Signed
