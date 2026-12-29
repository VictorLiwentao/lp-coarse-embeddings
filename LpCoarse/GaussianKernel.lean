module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Finite Gaussian Gram matrices on a real inner product space.
Hadamard powers preserve positive semidefiniteness. Taking their exponential
series and multiplying by a rank-one matrix gives the Gaussian kernel. -/

@[expose] public section
noncomputable section

namespace LpCoarse.Kernel
open Matrix Filter Real
open scoped MatrixOrder RealInnerProductSpace Topology

variable {J : Type*} [Fintype J] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem powers {M : Matrix J J ℝ} (hM : M.PosSemidef) (n : ℕ) :
    (Matrix.of (fun i j => M i j ^ n)).PosSemidef := by
  induction n with
  | zero =>
    convert posSemidef_vecMulVec_self_star (fun _ : J => (1:ℝ)) using 1
    ext i j
    simp [vecMulVec]
  | succ n ih =>
    convert ih.hadamard hM using 1
    ext i j
    simp [pow_succ]

theorem entry_exp {M : Matrix J J ℝ} (hM : M.PosSemidef) :
    (Matrix.of (fun i j => exp (M i j))).PosSemidef := by
  let E : ℕ → Matrix J J ℝ := fun n => (n.factorial : ℝ)⁻¹ • Matrix.of (fun i j => M i j ^ n)
  have he : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, E n) atTop
      (𝓝 (Matrix.of (fun i j => exp (M i j)))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hh := NormedSpace.expSeries_div_hasSum_exp (M i j)
    rw [← Real.exp_eq_exp_ℝ] at hh
    simp only [E,Matrix.sum_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,← div_eq_inv_mul]
    exact hh
  apply Matrix.posSemidef_is_closed.mem_of_tendsto he
  apply Eventually.of_forall
  intro s
  exact (Finset.sum_nonneg fun n _ => ((powers hM n).smul
    (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)).nonneg).posSemidef

theorem gaussian (x : J → H) {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of (fun i j => exp (-c * dist (x i) (x j)^2))).PosSemidef := by
  let a := fun i => exp (-c * ‖x i‖^2)
  have h := entry_exp ((posSemidef_gram ℝ x).smul (by positivity : 0 ≤ 2*c))
  convert (posSemidef_vecMulVec_self_star a).hadamard h using 1
  ext i j
  simp only [hadamard_apply,vecMulVec,Pi.star_apply,star_trivial,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul,gram_apply,dist_eq_norm,norm_sub_sq_real,a,
    ← Real.exp_add]
  congr 1
  ring

theorem factor {M : Matrix J J ℝ} (hM : M.PosSemidef) :
    ∃ v : J → EuclideanSpace ℝ J, ∀ i j, ⟪v i,v j⟫ = M i j := by
  classical
  let L := CFC.sqrt M
  have ht : Lᴴ * L = M := by
    have hl : IsSelfAdjoint L := (CFC.sqrt_nonneg M).isSelfAdjoint
    rw [← star_eq_conjTranspose,hl.star_eq]
    exact CFC.sqrt_mul_sqrt_self M hM.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => L j i),?_⟩
  intro i j
  conv_rhs => rw [← ht]
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply]
  simp [dotProduct,mul_comm]

theorem gaussian_vectors (x : J → H) {c : ℝ} (hc : 0 ≤ c) :
    ∃ v : J → EuclideanSpace ℝ J,
      ∀ i j, ‖v i - v j‖^2 = 2 * (1 - exp (-c * dist (x i) (x j)^2)) := by
  obtain ⟨v,hv⟩ := factor (gaussian x hc)
  refine ⟨v,?_⟩
  intro i j
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hv,hv,hv]
  simp
  ring

end LpCoarse.Kernel
