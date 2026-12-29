module

public import LpCoarse.Conditional
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Simultaneous coordinatewise limits of bounded families of sequence vectors -/

@[expose] public section
noncomputable section

namespace LpCoarse.Center
open Finset Filter
open scoped ENNReal Topology

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The topology for the successive subsequences is the product topology. -/
def PointLimit (x : ℕ → SeqSpace q) (y : SeqSpace q) : Prop :=
  ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))

omit [Fact (1 ≤ q)] in
theorem PointLimit.unique {x : ℕ → SeqSpace q} {y z : SeqSpace q}
    (hy : PointLimit x y) (hz : PointLimit x z) : y = z := by
  ext i
  exact tendsto_nhds_unique (hy i) (hz i)

theorem PointLimit.dist_le {x y : ℕ → SeqSpace q} {a b : SeqSpace q} {D : ℝ}
    (ha : PointLimit x a) (hb : PointLimit y b) (hd : ∀ n, dist (x n) (y n) ≤ D) :
    dist a b ≤ D := by
  simp only [dist_eq_norm] at hd ⊢
  refine lp.norm_le_of_tendsto (l := atTop) (F := fun n => x n - y n)
    (Eventually.of_forall hd) (tendsto_pi_nhds.mpr ?_)
  intro i
  exact (ha i).sub (hb i)

/-- Choose a single increasing subsequence for every state and coordinate.
The coordinate limits belong to the original sequence space. -/
theorem diagonal {X : Type} [Countable X] {B : ℝ} (f : ℕ → X → SeqSpace q)
    (hf : ∀ n x, ‖f n x‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : X → SeqSpace q), StrictMono φ ∧
      (∀ x, ‖g x‖ ≤ B) ∧ ∀ x, PointLimit (fun n => f (φ n) x) (g x) := by
  let K := Set.Icc (-B) B
  have hk : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hq : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))
  let a (n : ℕ) (x : X) (i : ℕ) : K :=
    ⟨f n x i, abs_le.mp (by rw [← Real.norm_eq_abs]; exact
      (lp.norm_apply_le_norm hq (f n x) i).trans (hf n x))⟩
  obtain ⟨b,_,φ,hφ,hb⟩ := isCompact_univ.tendsto_subseq (x := a) (fun _ => Set.mem_univ _)
  have hl (x : X) : Tendsto (fun n => ⇑(f (φ n) x)) atTop (𝓝 (fun i => (b x i).val)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_subtype_rng.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hb x) i)
  have hm (x : X) : Memℓp (fun i => (b x i).val) q := by
    refine lp.memℓp_of_tendsto (F := fun n => f (φ n) x)
      ((Metric.isBounded_closedBall (x := (0 : SeqSpace q)) (r := B)).subset ?_) (hl x)
    rintro _ ⟨n,rfl⟩
    simpa [Metric.mem_closedBall] using hf (φ n) x
  refine ⟨φ, fun x => ⟨_, hm x⟩, hφ, ?_, ?_⟩
  · intro x
    exact lp.norm_le_of_tendsto (l := atTop) (F := fun n => f (φ n) x)
      (Eventually.of_forall fun n => hf _ _) (hl x)
  · intro x i
    exact tendsto_pi_nhds.mp (hl x) i

section Average

variable {ι V : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem average_const (v : V) : average (fun _ : ι => v) = v := by
  simp only [average, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [mul_inv_cancel₀ (by positivity), one_smul]

theorem average_dist {f g : ι → V} {a : ℝ}
    (h : ∀ i, dist (f i) (g i) ≤ a) :
    dist (average f) (average g) ≤ a := by
  rw [dist_eq_norm, average, average, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, (Fintype.card ι : ℝ)⁻¹ * a := by
      refine sum_le_sum fun i _ => ?_
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = a := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem average_norm {f : ι → V} {a : ℝ} (h : ∀ i, ‖f i‖ ≤ a) :
    ‖average f‖ ≤ a := by
  have he := average_dist (g := fun _ => (0 : V)) (f := f) (a := a) (by simpa)
  simpa [average_const] using he

end Average

end LpCoarse.Center
