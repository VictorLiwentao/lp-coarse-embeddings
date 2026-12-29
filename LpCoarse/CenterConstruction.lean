module

public import LpCoarse.CenterConditional

/-!
# Prefix centers on variable-width sign arrays

This file discharges `CenterEstimates` and thus the successive-block
estimate in Section 5 for sequence targets.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset Filter
open scoped ENNReal Topology

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

namespace Center

def allowance (q η D : ℝ) : ℝ :=
  max (D ^ q) (3^q * (2^q * (2 * ((2*η)^q + 1)) + 1))

theorem allowance_pos (q : ℝ) {η D : ℝ} (hD : 0 < D) :
    0 < allowance q η D := lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) (le_max_left _ _)

variable {d k n : ℕ} {B D η r S : ℝ} {F : Mixed p → SeqSpace q}

lemma Tower.future (hp : 0 < p.toReal) (hq : 1 ≤ q.toReal)
    (hη : 0 < η) (hr : 0 < r) (hS : 0 < S) (hB : 0 ≤ B)
    (hd : 0 < d) (hk : 0 < k)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (H : Tower (fun x : State d k => F (input p S x)) 0 n B D)
    (j : ℕ) (hj : j ≤ k) (w : Widths) (t : Finset ℕ) :
    ∀ᶠ v in suffix j (k-j) w,
      projected (fun g : Cube (Grid d (H.width v)) => F (array p S (H.width v) g))
        (fun g => H.c j (pack g)) t ≤
      Fintype.card (Cube (Grid d (H.width v))) * allowance q.toReal η D := by
  have hb (v : Widths) (g : Cube (Grid d (H.width v))) :
      dist (F (array p S _ g)) 0 ≤ B := by
    have he := (H.valid k (Nat.zero_le _) le_rfl).bdd (pack g)
    simpa only [H.last,input_pack,dist_zero_right] using he
  have hh := H.mean_moment hj w t
  simp only [cond,input_pack] at hh
  have hv := projected_future (A := 1) hp hq hη hr hS hB hd hk F hn H.width H.positive
    (fun _ g => H.c j (pack g)) j (suffix j (k-j) w) t
    (fun _ g x => H.freeze_eq hj g x) hb (H.growth w) hh
  exact hv.mono fun _ h => h.trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

theorem Tower.makeCenters (hp : 0 < p.toReal) (hq : 1 ≤ q.toReal)
    (hη : 0 < η) (hr : 0 < r) (hS : 0 < S) (hB : 0 ≤ B)
    (hd : 0 < d) (hk : 0 < k)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η)
    (H : Tower (fun x : State d k => F (input p S x)) 0 n B D) :
    Nonempty (Centers (Ω := fun w => Cube (Grid d (H.width w)))
      (fun _ g => F (array p S _ g)) k (allowance q.toReal η D)) := by
  let z : State d k := fun _ => ⟨0,fun _ _ => false⟩
  refine ⟨⟨H.c 0 z,fun _ j x => H.c j (pack x),?_,?_,?_,?_,
    H.future hp hq hη hr hS hB hd hk hn⟩⟩
  · intro w
    funext x
    exact (H.valid 0 le_rfl (Nat.zero_le _)).agree _ _ fun _ h => by omega
  · intro w
    funext x
    simp only [H.last,input_pack]
  · exact fun _ hj w => H.finite hj w
  · intro w j hj x
    refine le_trans ?_ (le_max_left _ _)
    exact Real.rpow_le_rpow dist_nonneg (H.inc (⟨j,hj⟩ : Fin k) (Nat.zero_le _) (pack x))
      ENNReal.toReal_nonneg

end Center

open Center

/-- The subsequences and centers of Section 5 exist for every map. The
local bound in the definition supplies all required control of its values. -/
theorem centerEstimates (hp : 0 < p.toReal) (hq : 1 ≤ q.toReal)
    (F : Mixed p → SeqSpace q) : CenterEstimates F := by
  intro t r η ht hr hη hn
  obtain ⟨D,hD,hctrl⟩ := large_scale hr hη F hn (radius p.toReal t)
  refine ⟨allowance q.toReal η D,allowance_pos _ hD,?_⟩
  intro R S hR hS hst d k n hd hd' hk hn'
  have hk' : 0 < k := by
    have : 0 < (k:ℝ) := lt_of_lt_of_le (by nlinarith) hk
    exact_mod_cast this
  have hf : Step (fun x : State d k => F (input p S x)) D :=
    fun i x y h => hctrl _ _ (input_replace hp hR hS hst hd' hk i x y h)
  obtain ⟨B,hB,hgood⟩ := bounded_step hf
  obtain ⟨H⟩ := tower hn' hgood 0 (Nat.zero_le _)
  refine ⟨fun i => H.m i.val,fun i u => (H.widths i (Nat.zero_le _)).2 u,?_⟩
  exact H.makeCenters hp hq hη hr hS hB hd hk' hn

/-- Uniform linear q-moment after one choice of widths. -/
theorem blockEstimate (hp : 0 < p.toReal) (hq : 1 ≤ q.toReal)
    (F : Mixed p → SeqSpace q) : BlockEstimate F q.toReal :=
  blocks_of_centers (zero_lt_one.trans_le hq) (centerEstimates hp hq F)

end LpCoarse
