module

public import LpCoarse.CenterSuffix

/-!
# The conditional mean converges to the selected center

We telescope between the centers after averaging out exactly the unfrozen
signs. The inequality is uniform over the signs of the surviving prefix.
-/

@[expose] public section
noncomputable section

namespace LpCoarse.Center.Tower
open Finset Filter
open scoped ENNReal Topology

variable {d k n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
  {f : State d k → SeqSpace q} {B D : ℝ} (H : Tower f 0 n B D)

lemma freeze_eq {m : Fin k → ℕ} {j : ℕ} (hj : j ≤ k) (g x : Cube (Grid d m)) :
    H.c j (pack (freeze j g x)) = H.c j (pack g) := by
  apply (H.valid j (Nat.zero_le _) hj).agree
  intro l hl
  simp [pack,freeze,hl]

lemma avg_center {m : Fin k → ℕ} {j : ℕ} (hj : j ≤ k)
    (g : Cube (Grid d m)) (t : Finset ℕ) :
    cond j g t (H.c j) = project t (H.c j (pack g)) := by
  unfold cond
  simp only [H.freeze_eq hj]
  exact average_const _

lemma avg_step {j : ℕ} (i : Fin k) (hj : j ≤ i.val) (w : Widths)
    (t : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in suffix j (k-j) w, ∀ g : Cube (Grid d (H.width v)),
      dist (cond j g t (H.c (i.val+1))) (cond j g t (H.c i.val)) ≤ ε := by
  filter_upwards [H.blend_close i hj w t hε] with v hv
  intro g
  rw [← cond_blend i hj]
  exact average_dist fun x => hv (freeze j g x)

lemma mean_close {j : ℕ} (hj : j ≤ k) (w : Widths) (t : Finset ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in suffix j (k-j) w, ∀ g : Cube (Grid d (H.width v)),
      dist (cond j g t f) (project t (H.c j (pack g))) ≤ ε := by
  let δ := ε / (k+1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ v in suffix j (k-j) w, ∀ i : Fin k, j ≤ i.val →
      ∀ g : Cube (Grid d (H.width v)),
      dist (cond j g t (H.c (i.val+1))) (cond j g t (H.c i.val)) ≤ δ := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : j ≤ i.val
    · exact (H.avg_step i hi w t hd).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [he] with v hv
  intro g
  have step (l : ℕ) (hjl : j ≤ l) (hl : l ≤ k) :
      dist (cond j g t (H.c l)) (project t (H.c j (pack g))) ≤ (l : ℝ)*δ := by
    induction hjl with
    | refl =>
      rw [H.avg_center hj,dist_self]
      positivity
    | @step l h ih =>
      have hi := hv (⟨l,hl⟩ : Fin k) h g
      change dist (cond j g t (H.c (l+1))) (cond j g t (H.c l)) ≤ δ at hi
      rw [Nat.cast_succ]
      exact (dist_triangle _ (cond j g t (H.c l)) _).trans
        (by linarith only [hi,ih (by omega)])
  have hh := step k hj le_rfl
  rw [H.last] at hh
  refine hh.trans ?_
  unfold δ
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

lemma mean_moment {j : ℕ} (hj : j ≤ k) (w : Widths) (t : Finset ℕ) :
    ∀ᶠ v in suffix j (k-j) w,
      (∑ g : Cube (Grid d (H.width v)), dist (cond j g t f)
        (project t (H.c j (pack g))) ^ q.toReal) ≤
      Fintype.card (Cube (Grid d (H.width v))) * (1 : ℝ) := by
  filter_upwards [H.mean_close hj w t zero_lt_one] with v hv
  apply le_trans (b := ∑ _g : Cube (Grid d (H.width v)), (1 : ℝ))
  · exact sum_le_sum fun g _ => Real.rpow_le_one dist_nonneg (hv g) ENNReal.toReal_nonneg
  · simp

end LpCoarse.Center.Tower
