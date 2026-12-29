module

public import LpCoarse.ScaleSum
public import LpCoarse.Sharpness

/-! Coordinatewise lift of the scalar model to the actual real sequence
space. The product of squared differences and (q−2)-powers is summable
by Hölder with exponents q/2 and q/(q−2). -/

@[expose] public section
noncomputable section

namespace LpCoarse.Signed
open scoped ENNReal RealInnerProductSpace

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ}

theorem holder_piece (hp : 2 < p.toReal) (x y : SeqSpace p) :
    ∃ C : ℝ, HasSum (fun i => ‖x i‖^2 * ‖y i‖^(p.toReal-2)) C ∧
      C ≤ ‖x‖^2 * ‖y‖^(p.toReal-2) := by
  have hp' : 0 < p.toReal := by linarith
  have ht := sub_pos.mpr hp
  have hh : Real.HolderConjugate (p.toReal/2) (p.toReal/(p.toReal-2)) := by
    refine ⟨?_,by positivity,by positivity⟩
    field_simp
    ring
  have hx : HasSum (fun i => (‖x i‖^2)^(p.toReal/2)) ((‖x‖^2)^(p.toReal/2)) := by
    simp_rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),
      show 2 * (p.toReal/2) = p.toReal by ring]
    exact lp.hasSum_norm hp' x
  have hy : HasSum (fun i => (‖y i‖^(p.toReal-2))^(p.toReal/(p.toReal-2)))
      ((‖y‖^(p.toReal-2))^(p.toReal/(p.toReal-2))) := by
    simp_rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ ht.ne']
    exact lp.hasSum_norm hp' y
  obtain ⟨C,_,hc,hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
    (f := fun i => ‖x i‖ ^ 2) (g := fun i => ‖y i‖ ^ (p.toReal-2))
    (A := ‖x‖^2) (B := ‖y‖^(p.toReal-2))
    hh (by positivity) (by positivity) (fun _ => by positivity) (fun _ => by positivity) hx hy
  exact ⟨C,hs,hc⟩

namespace Model

variable (A : Model ℝ p.toReal ε)

theorem squared_sum (hp : 2 < p.toReal) (b : Bool) (x y : SeqSpace p) :
    ∃ C : ℝ, HasSum (fun i => ‖A.U b (x i) - A.U b (y i)‖ ^ 2) C ∧
      C ≤ A.M * ‖x-y‖^2 * (‖x‖^(p.toReal-2) + ‖y‖^(p.toReal-2)) := by
  obtain ⟨S,hs,hs'⟩ := holder_piece hp (x-y) x
  obtain ⟨T,ht,ht'⟩ := holder_piece hp (x-y) y
  let f := fun i => ‖A.U b (x i) - A.U b (y i)‖ ^ 2
  have hh : ∀ i, f i ≤ A.M * (‖(x-y) i‖^2 * ‖x i‖^(p.toReal-2) +
      ‖(x-y) i‖^2 * ‖y i‖^(p.toReal-2)) := by
    intro i
    rw [← mul_add,← mul_assoc,lp.coeFn_sub,Pi.sub_apply]
    exact A.lip b _ _
  have hu := (hs.add ht).mul_left A.M
  have h : Summable f := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hh hu.summable
  refine ⟨_,h.hasSum,(hasSum_le hh h.hasSum hu).trans ?_⟩
  rw [mul_assoc, mul_add (‖x-y‖^2)]
  exact mul_le_mul_of_nonneg_left (add_le_add hs' ht') A.nonneg

def seqVector (hp : 2 < p.toReal) (b : Bool) (x : SeqSpace p) : Direct ℕ A.H :=
  ⟨fun i => A.U b (x i),direct_mem _ (by
    obtain ⟨_,hs,_⟩ := A.squared_sum hp b x 0
    simpa [A.zero] using hs.summable)⟩

theorem seq_lip (hp : 2 < p.toReal) (b : Bool) (x y : SeqSpace p) :
    ‖A.seqVector hp b x - A.seqVector hp b y‖ ^ 2 ≤
      A.M * ‖x-y‖^2 * (‖x‖^(p.toReal-2) + ‖y‖^(p.toReal-2)) := by
  obtain ⟨C,hs,hs'⟩ := A.squared_sum hp b x y
  exact ((direct_norm (A.seqVector hp b x) (A.seqVector hp b y)).unique hs).le.trans hs'

theorem seq_error (hp : 2 < p.toReal) (x y : SeqSpace p) :
    |(-1/2:ℝ) * ⟪A.seqVector hp true x - A.seqVector hp true y,
        A.seqVector hp false x - A.seqVector hp false y⟫ -
      ‖x-y‖^p.toReal| ≤ ε * ‖x-y‖^p.toReal := by
  have hn := lp.hasSum_norm (by linarith : 0 < p.toReal) (x-y)
  have hv := direct_pair (A.seqVector hp true x) (A.seqVector hp true y)
    (A.seqVector hp false x) (A.seqVector hp false y)
  exact sum_abs_bound (hv.sub hn) (hn.mul_left ε) (fun i => A.error (x i) (y i))

def lift (hp : 2 < p.toReal) : Model (SeqSpace p) p.toReal ε where
  H := Direct ℕ A.H
  U := A.seqVector hp
  zero b := by
    apply lp.ext
    funext i
    exact A.zero b
  M := A.M
  nonneg := A.nonneg
  lip := A.seq_lip hp
  error := A.seq_error hp

end Model

end LpCoarse.Signed
