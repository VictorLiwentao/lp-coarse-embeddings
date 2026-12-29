module

public import LpCoarse.SequenceModel

/-!
The signed quadratic approximation on real ℓq. A model gives two vectors,
placed in an orthogonal direct sum. We use the symmetric polarization of
their cross inner product. The factor 1/4 makes the diagonal value equal
to −1/2 times the cross inner product.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open scoped ENNReal RealInnerProductSpace

namespace Signed.Model
variable {E : Type} [NormedAddCommGroup E] {q ε : ℝ} (A : Model E q ε)

abbrev Both := PiLp 2 (fun _ : Bool => A.H)

def pick (b : Bool) : A.Both →ₗ[ℝ] A.H := PiLp.projₗ 2 (fun _ : Bool => A.H) b

def cross (b : Bool) : A.Both →ₗ[ℝ] A.Both →ₗ[ℝ] ℝ :=
  (innerₗ A.H).compl₁₂ (A.pick b) (A.pick (!b))

def form : A.Both →ₗ[ℝ] A.Both →ₗ[ℝ] ℝ :=
  (-1/4:ℝ) • (A.cross true + A.cross false)

theorem form_apply (x y : A.Both) :
    A.form x y = -1/4 * (⟪x true,y false⟫ + ⟪x false,y true⟫) := rfl

theorem form_symmetric (x y : A.Both) : A.form x y = A.form y x := by
  rw [form_apply,form_apply,real_inner_comm (x true) (y false),
    real_inner_comm (x false) (y true),add_comm]

theorem diagonal (x : A.Both) : A.form x x = -1/2 * ⟪x true,x false⟫ := by
  rw [form_apply,real_inner_comm (x false) (x true)]
  ring

theorem bound (x : A.Both) : |A.form x x| ≤ (1 + 2*A.M) * ‖x‖^2 := by
  rw [diagonal,abs_mul]
  have h := (abs_real_inner_le_norm (x true) (x false)).trans
    (mul_le_mul (PiLp.norm_apply_le x true) (PiLp.norm_apply_le x false)
      (norm_nonneg _) (norm_nonneg _))
  norm_num
  nlinarith [mul_nonneg A.nonneg (sq_nonneg ‖x‖)]

def both (z x : E) : A.Both := WithLp.toLp 2 (fun b => A.U b (x-z))

theorem both_lip (z x y : E) :
    ‖A.both z x - A.both z y‖ ^ 2 ≤
      (1 + 2*A.M) * dist x y ^ 2 * (dist x z ^ (q-2) + dist y z ^ (q-2)) := by
  have h := fun b => A.lip b (x-z) (y-z)
  simp only [sub_sub_sub_cancel_right] at h
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_bool]
  simp only [both,PiLp.sub_apply,dist_eq_norm]
  linarith only [h true,h false,show 0 ≤ ‖x-y‖^2 * (‖x-z‖^(q-2) + ‖y-z‖^(q-2)) by positivity]

def approx : Approx E q ε where
  H := A.Both
  B := A.form
  Φ := A.both
  M := 1 + 2*A.M
  pos := by linarith [A.nonneg]
  bound := A.bound
  error z x y := by
    dsimp only
    rw [diagonal,dist_eq_norm]
    have h := A.error (x-z) (y-z)
    rw [sub_sub_sub_cancel_right] at h
    exact h
  lip := A.both_lip

end Signed.Model

theorem scalar_signed {q : ℝ} (hq : 2 < q) : SignedApproximation ℝ q := by
  intro ε hε
  obtain ⟨A⟩ := Signed.scalar_model hq hε
  exact ⟨A.approx⟩

theorem sequence_signed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p.toReal) :
    SignedApproximation (SeqSpace p) p.toReal := by
  intro ε hε
  obtain ⟨A⟩ := Signed.scalar_model hp hε
  exact ⟨(A.lift hp).approx⟩

end LpCoarse
