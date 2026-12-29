module

public import LpCoarse.CenterMeans

/-!
# Iterated eventuality over the future widths

All convergence for one column is uniform over the finitely many signs
on a fixed earlier prefix. Later widths can change freely.
-/

@[expose] public section
noncomputable section

namespace LpCoarse.Center
open Finset Filter
open scoped ENNReal Topology

variable {d k n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
  {f : State d k → SeqSpace q} {B D : ℝ}

lemma earlier {Q : Widths → Prop} {i j : ℕ} (hik : i ≤ k) (hji : j ≤ i)
    (h : ∀ w, ∀ᶠ v in suffix i (k-i) w, Q v) :
    ∀ w, ∀ᶠ v in suffix j (k-j) w, Q v := by
  induction hji using Nat.decreasingInduction with
  | self => exact h
  | of_succ j hj ih =>
    intro w
    rw [show k-j = (k-(j+1))+1 by omega, suffix,eventually_bind]
    exact Eventually.of_forall fun _ => ih _

lemma at_level {Q : Widths → Prop} {i j : ℕ} (hik : i < k) (hji : j ≤ i)
    (h : ∀ w : Widths, ∀ᶠ u : ℕ in atTop, ∀ v : Widths,
      (∀ l < i, v l = w l) → v i = u → Q v) :
    ∀ w, ∀ᶠ v in suffix j (k-j) w, Q v := by
  apply earlier hik.le hji
  intro w
  rw [show k-i = (k-(i+1))+1 by omega, suffix,eventually_bind]
  apply (h w).mono
  intro u hu
  apply (fixed_prefix (i+1) (k-(i+1)) (Function.update w i u)).mono
  intro v hv
  apply hu
  · intro l hl
    rw [hv l (by omega),Function.update_of_ne hl.ne]
  · rw [hv i (by omega),Function.update_self]

lemma index_tendsto (w : Widths) {i j : ℕ} (hik : i < k) (hji : j ≤ i) :
    Tendsto (fun v => v i) (suffix j (k-j) w) atTop := by
  refine tendsto_atTop.2 fun r => at_level hik hji (fun _ => ?_) w
  filter_upwards [eventually_ge_atTop r] with u hu
  intro v _ e
  exact e.symm ▸ hu

lemma reproduce {m m' : Fin k → ℕ} {j : ℕ}
    (h : ∀ i : Fin k, i.val < j → m i = m' i)
    (x : Cube (Grid d m)) :
    ∃ y : Cube (Grid d m'), Agree j (pack x) (pack y) := by
  have hc (i : Fin k) : ∃ b : Bits d (m' i), i.val < j → pack x i = ⟨m' i,b⟩ := by
    by_cases hi : i.val < j
    · have he := h i hi
      generalize ha : m' i = w
      rw [← ha,← he]
      exact ⟨cols x i,fun _ => rfl⟩
    · exact ⟨fun _ _ => false, fun e => (hi e).elim⟩
  choose b hb using hc
  exact ⟨fun p => b p.2.1 p.1 p.2.2,fun i hi => hb i hi⟩

namespace Tower

variable (H : Tower f 0 n B D)

def width (w : Widths) (i : Fin k) := H.m i.val (w i.val)

lemma positive (w : Widths) (i : Fin k) : 0 < H.width w i :=
  ((H.widths i (Nat.zero_le _)).2 _).1

lemma width_agree {j : ℕ} {v w : Widths} (h : ∀ l < j, v l = w l) :
    ∀ i : Fin k, i.val < j → H.width v i = H.width w i := by
  intro i hi
  rw [width,width,h i.val hi]

lemma finite {j : ℕ} (hj : j ≤ k) (w : Widths) :
    ∃ L : Set (SeqSpace q), L.Finite ∧ ∀ v : Widths,
      (∀ i < j, v i = w i) → ∀ x : Cube (Grid d (H.width v)), H.c j (pack x) ∈ L := by
  refine ⟨Set.range (fun y : Cube (Grid d (H.width w)) => H.c j (pack y)),
    Set.finite_range _, ?_⟩
  intro v hv x
  obtain ⟨y,hy⟩ := reproduce (H.width_agree hv) x
  exact ⟨y, ((H.valid j (Nat.zero_le _) hj).agree _ _ hy).symm⟩

lemma growth {j : ℕ} (w : Widths) (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ v in suffix j (k-j) w, (d:ℝ) *
      (∑ i : Fin k, if i.val < j then 0 else (H.width v i : ℝ)⁻¹) ≤ ρ := by
  have h (i : Fin k) : Tendsto
      (fun v => if i.val < j then 0 else (H.width v i : ℝ)⁻¹)
      (suffix j (k-j) w) (𝓝 0) := by
    by_cases hi : i.val < j
    · simp [hi,tendsto_const_nhds]
    simp only [hi,ite_false]
    have ht := (H.widths i (Nat.zero_le _)).1.comp
      (index_tendsto w i.isLt (le_of_not_gt hi))
    exact (tendsto_natCast_atTop_atTop.comp ht).inv_tendsto_atTop
  have hs := (tendsto_finsetSum (f := fun i v =>
    if i.val < j then 0 else (H.width v i : ℝ)⁻¹) univ (fun i _ => h i)).const_mul (d:ℝ)
  simp only [sum_const_zero,mul_zero] at hs
  exact hs.eventually (ge_mem_nhds hρ)

lemma blend_agree (i : Fin k) {x y : State d k} (he : Agree i.val x y) (w : ℕ) :
    blend (H.c (i.val+1)) i w x = blend (H.c (i.val+1)) i w y := by
  unfold blend
  congr 1
  funext b
  apply (H.valid (i.val+1) (Nat.zero_le _) i.isLt).agree
  intro l hl
  by_cases e : l = i
  · simp [e]
  · rw [Function.update_of_ne e, Function.update_of_ne e]
    exact he l (by have := Fin.val_ne_of_ne e; omega)

lemma blend_close {j : ℕ} (i : Fin k) (hj : j ≤ i.val) (w : Widths)
    (t : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in suffix j (k-j) w, ∀ x : Cube (Grid d (H.width v)),
      dist (project t (blend (H.c (i.val+1)) i (H.width v i) (pack x)))
        (project t (H.c i.val (pack x))) ≤ ε := by
  refine at_level i.isLt hj (fun w' => ?_) w
  have hs : ∀ᶠ u : ℕ in atTop, ∀ y : Cube (Grid d (H.width w')),
      dist (project t (blend (H.c (i.val+1)) i (H.m i.val u) (pack y)))
        (project t (H.c i.val (pack y))) ≤ ε := by
    refine Filter.eventually_all.mpr fun y => ?_
    have ht := (H.lim i (Nat.zero_le _) (pack y)).projected t
    exact (Metric.tendsto_nhds.mp ht ε hε).mono fun _ h => h.le
  filter_upwards [hs] with u hu
  intro v hv hv' x
  obtain ⟨y,hy⟩ := reproduce (H.width_agree hv) x
  rw [H.blend_agree i hy, (H.valid i.val (Nat.zero_le _) i.isLt.le).agree _ _ hy,
    width,hv']
  exact hu y

end Tower
end LpCoarse.Center
