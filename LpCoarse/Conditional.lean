module

public import LpCoarse.Blocks
public import LpCoarse.Future
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Identify the finite-projection input to the block argument using
the conditional mean on the actual sign arrays. -/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset Filter
open scoped ENNReal

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

abbrev FinitePart (q : ℝ≥0∞) (t : Finset ℕ) := PiLp q (fun _ : t => ℝ)

def project (t : Finset ℕ) (v : SeqSpace q) : FinitePart q t :=
  WithLp.toLp q (fun i => v i.val)

omit [Fact (1 ≤ q)] in
theorem project_dist (hq : 0 < q.toReal) (t : Finset ℕ) (x y : SeqSpace q) :
    dist (project t x) (project t y) ^ q.toReal =
      ∑ n ∈ t, dist (x n) (y n) ^ q.toReal := by
  rw [PiLp.dist_eq_sum hq,one_div,Real.rpow_inv_rpow (by positivity) hq.ne']
  exact t.sum_attach (fun n => dist (x n) (y n) ^ q.toReal)

theorem project_contracts (hq : 0 < q.toReal) (t : Finset ℕ) (x y : SeqSpace q) :
    dist (project t x) (project t y) ≤ dist x y := by
  rw [← Real.rpow_le_rpow_iff dist_nonneg dist_nonneg hq,project_dist hq]
  simpa only [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply] using lp.sum_rpow_le_norm_rpow hq (x-y) t

variable {d k : ℕ} {m : Fin k → ℕ}

theorem swap_future (j : ℕ) (g x : Cube (Grid d m)) :
    freeze j (freeze j g x) (freeze j x g) = g := by
  ext i
  simp only [freeze]
  split <;> rfl

def resample (j : ℕ) : Equiv.Perm (Cube (Grid d m) × Cube (Grid d m)) where
  toFun p := (freeze j p.1 p.2,freeze j p.2 p.1)
  invFun p := (freeze j p.1 p.2,freeze j p.2 p.1)
  left_inv p := by simp [swap_future]
  right_inv p := by simp [swap_future]

theorem freeze_sum (j : ℕ) (L : Cube (Grid d m) → ℝ) :
    (∑ g, ∑ x, L (freeze j g x)) = Fintype.card (Cube (Grid d m)) * ∑ g, L g := by
  have he := Equiv.sum_comp (resample j) (fun p => L p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simpa only [resample,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] using he

theorem conditional_bound (hq : 0 < q.toReal) {A U : ℝ} (t : Finset ℕ) (j : ℕ)
    (f c : Cube (Grid d m) → SeqSpace q)
    (hfix : ∀ g x, c (freeze j g x) = c g)
    (hvar : ∀ g, let u := fun x => project t (f (freeze j g x))
                 (∑ x, dist (u x) (average u) ^ q.toReal) ≤ Fintype.card (Cube (Grid d m)) * U)
    (hmean : (∑ g, dist (average (fun x => project t (f (freeze j g x)))) (project t (c g))
      ^ q.toReal) ≤ Fintype.card (Cube (Grid d m)) * A) :
    projected f c t ≤ Fintype.card (Cube (Grid d m)) * (3^q.toReal * (U+A)) := by
  let N : ℝ := Fintype.card (Cube (Grid d m))
  let L := fun g => dist (project t (f g)) (project t (c g)) ^ q.toReal
  let μ := fun g => average (fun x => project t (f (freeze j g x)))
  let e := fun g => dist (μ g) (project t (c g)) ^ q.toReal
  have hh : ∀ g, (∑ x, L (freeze j g x)) ≤
      3^q.toReal * (N * U + N * e g) := by
    intro g
    have hs : ∀ x, L (freeze j g x) ≤ 3^q.toReal *
        (dist (project t (f (freeze j g x))) (μ g)^q.toReal + e g) := by
      intro x
      unfold L
      rw [hfix]
      have he := four_points hq (project t (f (freeze j g x))) (μ g)
        (project t (c g)) (project t (c g))
      simpa only [dist_self,Real.zero_rpow hq.ne',add_zero] using he
    apply (sum_le_sum (s := univ) (fun x _ => hs x)).trans
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (hvar g) _) (by positivity)
  have hh' := sum_le_sum (s := univ) (fun g _ => hh g)
  rw [freeze_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hh'
  have he : ∑ g, e g ≤ N * A := hmean
  apply le_of_mul_le_mul_left _ (by unfold N; positivity : 0 < N)
  have hL : projected f c t = ∑ g, L g := by simp only [projected,L,project_dist hq]
  rw [hL]
  change N * (∑ g, L g) ≤ N * (N * (3^q.toReal * (U+A)))
  apply hh'.trans
  change 3^q.toReal * (N * (N * U) + N * ∑ g, e g) ≤ _
  have hN : 0 < N := by unfold N; positivity
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3^q.toReal * N)]

set_option maxHeartbeats 800000 in
/-- Obtain exactly the type of eventual bound in `Centers.future` from
an estimate on the actual conditional averages. The required smallness of
the reciprocal widths is eventual for each fixed finite projection. -/
theorem projected_future {S η r A B : ℝ} (hp : 0 < p.toReal) (hq : 1 ≤ q.toReal)
    (hη : 0 < η) (hr : 0 < r) (hS : 0 < S) (hB : 0 ≤ B)
    (hd : 0 < d) (hk : 0 < k)
    (F : Mixed p → SeqSpace q)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (m : Widths → Fin k → ℕ) (hm : ∀ w i, 0 < m w i)
    (c : ∀ w, Cube (Grid d (m w)) → SeqSpace q)
    (j : ℕ) (l : Filter Widths) (t : Finset ℕ)
    (hfix : ∀ w g x, c w (freeze j g x) = c w g)
    (hb : ∀ w (g : Cube (Grid d (m w))), dist (F (array p S _ g)) 0 ≤ B)
    (hg : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ w in l,
      (d : ℝ) * (∑ i : Fin k, if i.val < j then 0 else (m w i : ℝ)⁻¹) ≤ ρ)
    (hmean : ∀ᶠ w in l, (∑ g : Cube (Grid d (m w)),
      dist (average (fun x => project t (F (array p S (m w) (freeze j g x)))))
        (project t (c w g)) ^ q.toReal) ≤ Fintype.card (Cube (Grid d (m w))) * A) :
    ∀ᶠ w in l, projected (fun g => F (array p S (m w) g)) (c w) t ≤
      Fintype.card (Cube (Grid d (m w))) *
        (3^q.toReal * (2^q.toReal * (2 * ((2*η)^q.toReal + 1)) + A)) := by
  have hq' := zero_lt_one.trans_le hq
  let K := Metric.closedBall (project t (0 : SeqSpace q)) B
  have hK : IsCompact K := isCompact_closedBall _ _
  have h0 : K.Nonempty := ⟨_,Metric.mem_closedBall_self hB⟩
  have hl : ∀ x y, dist x y ≤ r → dist (project t (F x)) (project t (F y)) ≤ η :=
    fun x y h => (project_contracts hq' t _ _).trans (hn x y h)
  obtain ⟨ρ,hρ,h⟩ := future_moment (p := p) (V := FinitePart q t) hq hη hr hp hd hk hS (fun x => project t (F x)) hl K hK h0
  apply (hmean.and (hg ρ hρ)).mono
  intro w hw
  apply conditional_bound (d := d) (k := k) (m := m w) (A := A)
    (U := 2^q.toReal * (2 * ((2*η)^q.toReal + 1))) hq' t j
    (fun g => F (array p S (m w) g)) (c w) (hfix w) _ hw.1
  exact h j (m w) (hm w) hw.2 (fun g => Metric.mem_closedBall.mpr
    ((project_contracts hq' t _ _).trans (hb w g)))

end LpCoarse
