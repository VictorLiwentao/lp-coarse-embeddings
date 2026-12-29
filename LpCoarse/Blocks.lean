module

public import LpCoarse.Scales

/-!
Successive blocks, from uniform increment bounds and estimates on every
fixed finite projection to a single choice of widths with small q-moment.
The iteration uses nested eventuality filters on width indices.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset Filter
open scoped ENNReal Topology

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {G : Type} [Fintype G]

/-- Unnormalized q-moment of the distance on a finite set of coordinates. -/
def projected (f g : G → SeqSpace q) (s : Finset ℕ) : ℝ :=
  ∑ x, ∑ n ∈ s, dist (f x n) (g x n) ^ q.toReal

omit [Fact (1 ≤ q)] in
theorem projected_mono (f g : G → SeqSpace q) {s t : Finset ℕ} (h : s ⊆ t) :
    projected f g s ≤ projected f g t := by
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

omit [Fact (1 ≤ q)] in
theorem projected_split (f g : G → SeqSpace q) (s t : Finset ℕ) :
    projected f g s = projected f g (s ∩ t) + projected f g (s \ t) := by
  rw [projected, projected, projected, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simpa only [filter_mem_eq_inter, filter_notMem_eq_sdiff]
    using (sum_filter_add_sum_filter_not s (· ∈ t)
      (fun n => dist (f x n) (g x n) ^ q.toReal)).symm

theorem projected_le (hq : 0 < q.toReal) (f g : G → SeqSpace q) (s : Finset ℕ) :
    projected f g s ≤ ∑ x, dist (f x) (g x) ^ q.toReal := by
  apply sum_le_sum
  intro x _
  simpa only [dist_eq_norm,lp.coeFn_sub,Pi.sub_apply]
    using lp.sum_rpow_le_norm_rpow hq (f x - g x) s

theorem projected_tendsto (hq : 0 < q.toReal) (f g : G → SeqSpace q) :
    Tendsto (projected f g) atTop (𝓝 (∑ x, dist (f x) (g x) ^ q.toReal)) := by
  apply tendsto_finsetSum (f := fun x s => ∑ n ∈ s, dist (f x n) (g x n) ^ q.toReal)
  intro x _
  suffices HasSum (fun n => dist (f x n) (g x n) ^ q.toReal)
      (dist (f x) (g x) ^ q.toReal) from this
  simpa only [dist_eq_norm,lp.coeFn_sub,Pi.sub_apply] using lp.hasSum_norm hq (f x - g x)

theorem four_points {V : Type*} [MetricSpace V] {p : ℝ} (hp : 0 < p) (x y z t : V) :
    dist x t ^ p ≤ 3^p * (dist x y ^ p + dist y z ^ p + dist z t ^ p) := by
  let M := max (dist x y) (max (dist y z) (dist z t))
  have h1 : dist x y ≤ M := le_max_left _ _
  have h2 : dist y z ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : dist z t ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have h4 : dist x t ≤ 3 * M := by linarith [dist_triangle x y t, dist_triangle y z t]
  apply (Real.rpow_le_rpow dist_nonneg h4 hp.le).trans
  rw [Real.mul_rpow (by norm_num) (dist_nonneg.trans h1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold M
  rcases max_choice (dist x y) (max (dist y z) (dist z t)) with h|h
  · rw [h]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · rw [h]
    rcases max_choice (dist y z) (dist z t) with h'|h'
    · rw [h']
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · rw [h']
      exact le_add_of_nonneg_left (by positivity)

omit [Fact (1 ≤ q)] in
theorem block_bound (hq : 0 < q.toReal) (f u v z : G → SeqSpace q) (s : Finset ℕ) :
    projected f z s ≤ 3^q.toReal * (projected f u s + projected u v s + projected v z s) := by
  simp only [projected, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => four_points hq _ _ _ _

/-- The algebra of the successive-block estimate. A cutoff can be any finite
set of coordinates. No nesting is needed, since we bound each initial part
by induction on the number of columns. -/
theorem successive_blocks (hq : 0 < q.toReal)
    (f z : G → SeqSpace q) (c : ℕ → G → SeqSpace q)
    {k : ℕ} {B : ℝ} (h0 : c 0 = z) (hk : c k = f)
    (hstep : ∀ j < k, ∀ s, projected (c (j+1)) (c j) s ≤ B)
    (hcut : ∀ j ≤ k, ∃ t : Finset ℕ, projected f (c j) t ≤ B ∧
      ∀ s : Finset ℕ, Disjoint s t → projected (c j) z s ≤ B) :
    ∑ x, dist (f x) (z x) ^ q.toReal ≤ 2*B + k * (3^q.toReal * (3*B)) := by
  let L := 3^q.toReal * (3*B)
  have hi : ∀ j ≤ k, ∃ t : Finset ℕ, projected f z t ≤ B + j*L ∧
      ∀ s : Finset ℕ, Disjoint s t → projected (c j) z s ≤ B := by
    intro j hj
    induction j with
    | zero =>
      obtain ⟨t,ht,h⟩ := hcut 0 hj
      exact ⟨t, by simpa [h0] using ht, h⟩
    | succ j ih =>
      obtain ⟨t,ht,ht'⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨u,hu,hu'⟩ := hcut _ hj
      refine ⟨u,?_,hu'⟩
      have h1 := (projected_mono f z (show u ∩ t ⊆ t from inter_subset_right)).trans ht
      have h2 := (projected_mono f (c (j+1)) (sdiff_subset (s := u) (t := t))).trans hu
      have h3 := hstep j hj (u \ t)
      have h4 := ht' (u \ t) sdiff_disjoint
      have he : projected f z (u \ t) ≤ L :=
        (block_bound hq f (c (j+1)) (c j) z (u \ t)).trans
          (mul_le_mul_of_nonneg_left (by linarith only [h2,h3,h4]) (by positivity))
      rw [projected_split f z u t, Nat.cast_succ]
      linarith
  obtain ⟨t,ht,h⟩ := hi k le_rfl
  rw [hk] at h
  apply le_of_tendsto (projected_tendsto hq f z)
  apply Eventually.of_forall
  intro s
  rw [projected_split f z s t]
  have hp := (projected_mono f z (show s ∩ t ⊆ t from inter_subset_right)).trans ht
  change _ ≤ 2*B + k*L
  linarith [h (s \ t) sdiff_disjoint]

omit [Fact (1 ≤ q)] in
theorem finite_tails (hq : 0 < q.toReal) (z : SeqSpace q) (L : Set (SeqSpace q))
    (hL : L.Finite) {A : ℝ} (hA : 0 < A) :
    ∃ t : Finset ℕ, ∀ y ∈ L, ∀ s : Finset ℕ, Disjoint s t →
      (∑ n ∈ s, dist (y n) (z n) ^ q.toReal) ≤ A := by
  have he : ∀ y : SeqSpace q, ∃ t : Finset ℕ, ∀ s : Finset ℕ, Disjoint s t →
      (∑ n ∈ s, dist (y n) (z n) ^ q.toReal) ≤ A := by
    intro y
    obtain ⟨t,ht⟩ := summable_iff_vanishing_norm.mp (lp.hasSum_norm hq (y-z)).summable A hA
    refine ⟨t,fun s hs => ?_⟩
    have h := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (ht s hs).le :
      |∑ n ∈ s, ‖(y-z) n‖ ^ q.toReal| ≤ A)
    simpa only [dist_eq_norm, lp.coeFn_sub, Pi.sub_apply] using h
  choose t ht using he
  classical
  refine ⟨hL.toFinset.biUnion t,fun y hy s hs => ht y s ?_⟩
  exact Disjoint.mono_right (subset_biUnion_of_mem t (hL.mem_toFinset.mpr hy)) hs

abbrev Widths := ℕ → ℕ

/-- Set width indices j through j+m-1 successively, taking the limit
in the last index first. -/
def suffix (j : ℕ) (m : ℕ) (w : Widths) : Filter Widths :=
  match m with
  | 0 => pure w
  | m+1 => (atTop : Filter ℕ).bind fun i => suffix (j+1) m (Function.update w j i)

theorem fixed_prefix (j m : ℕ) (w : Widths) :
    ∀ᶠ v in suffix j m w, ∀ i < j, v i = w i := by
  induction m generalizing j w with
  | zero => simp [suffix,eventually_pure]
  | succ m ih =>
    rw [suffix,eventually_bind]
    apply Eventually.of_forall
    intro x
    apply (ih (j+1) (Function.update w j x)).mono
    intro v hv i hi
    rw [hv i (by omega), Function.update_of_ne hi.ne]

/-- Select one array satisfying every prefix condition. At each level
only the conditions of earlier levels need to be preserved. -/
theorem select_widths (k : ℕ) (Q : ℕ → Widths → Prop)
    (hQ : ∀ j ≤ k, ∀ w, ∀ᶠ v in suffix j (k-j) w, Q j v) :
    ∃ w, ∀ j ≤ k, Q j w := by
  have aux : ∀ m j : ℕ, j + m = k → ∀ w,
      (∀ᶠ v in suffix j m w, ∀ i < j, Q i v) → ∃ w, ∀ i ≤ k, Q i w := by
    intro m
    induction m with
    | zero =>
      intro j hj w h
      have he := h.and (by simpa [show k-j = 0 by omega] using hQ j (by omega) w :
        ∀ᶠ v in suffix j 0 w, Q j v)
      rw [suffix,eventually_pure] at he
      refine ⟨w,fun i hi => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ j by omega) with hi'|hij
      · exact he.1 i hi'
      · exact hij.symm ▸ he.2
    | succ m ih =>
      intro j hj w h
      have he := h.and (by simpa [show k-j = m+1 by omega] using hQ j (by omega) w :
        ∀ᶠ v in suffix j (m+1) w, Q j v)
      rw [suffix,eventually_bind] at he
      obtain ⟨x,hx⟩ := he.exists
      apply ih (j+1) (by omega) (Function.update w j x)
      apply hx.mono
      intro v hv i hi
      rcases lt_or_eq_of_le (show i ≤ j by omega) with hi'|hij
      · exact hv.1 i hi'
      · exact hij.symm ▸ hv.2
  exact aux k 0 (by omega) (fun _ => 0) (Eventually.of_forall (by simp))

section Centers

variable {Ω : Widths → Type} [∀ w, Fintype (Ω w)]

/-- Data of Section 5 before any widths or projection cutoffs are selected.
A finite range of centers over each fixed prefix suffices. In the paper
the center depends only on the signs and widths of that prefix. -/
structure Centers (f : ∀ w, Ω w → SeqSpace q) (k : ℕ) (A : ℝ) where
  z : SeqSpace q
  c : ∀ w, ℕ → Ω w → SeqSpace q
  first : ∀ w, c w 0 = fun _ => z
  last : ∀ w, c w k = f w
  finite : ∀ j ≤ k, ∀ w : Widths, ∃ L : Set (SeqSpace q), L.Finite ∧
    ∀ v : Widths, (∀ i < j, v i = w i) → ∀ x, c v j x ∈ L
  increment : ∀ w j, j < k → ∀ x, dist (c w (j+1) x) (c w j x) ^ q.toReal ≤ A
  future : ∀ j ≤ k, ∀ (w : Widths) (t : Finset ℕ),
    ∀ᶠ v in suffix j (k-j) w,
      projected (f v) (c v j) t ≤ Fintype.card (Ω v) * A

/-- Uniform finite tails can be arranged before the next width is known. -/
theorem choose_blocks {f : ∀ w, Ω w → SeqSpace q} {k : ℕ} {A : ℝ}
    (hq : 0 < q.toReal) (hA : 0 < A) (H : Centers f k A) :
    ∃ w : Widths, ∀ j ≤ k, ∃ t : Finset ℕ,
      projected (f w) (H.c w j) t ≤ Fintype.card (Ω w) * A ∧
        ∀ s : Finset ℕ, Disjoint s t →
          projected (H.c w j) (fun _ => H.z) s ≤ Fintype.card (Ω w) * A := by
  apply select_widths k (fun j w => ∃ t : Finset ℕ,
    projected (f w) (H.c w j) t ≤ Fintype.card (Ω w) * A ∧
      ∀ s : Finset ℕ, Disjoint s t →
        projected (H.c w j) (fun _ => H.z) s ≤ Fintype.card (Ω w) * A)
  intro j hj w
  obtain ⟨L,hL,hc⟩ := H.finite j hj w
  obtain ⟨t,ht⟩ := finite_tails hq H.z L hL hA
  apply ((H.future j hj w t).and (fixed_prefix j (k-j) w)).mono
  intro v hv
  refine ⟨t,hv.1,fun s hs => ?_⟩
  simpa only [projected,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun x _ => ht _ (hc v hv.2 x) s hs)

theorem linear_moment {f : ∀ w, Ω w → SeqSpace q} {k : ℕ} {A : ℝ}
    (hq : 0 < q.toReal) (hA : 0 < A) (hk : 0 < k) (H : Centers f k A) :
    ∃ w : Widths, ∑ x, dist (f w x) H.z ^ q.toReal ≤
      Fintype.card (Ω w) * (((2 + 3 * 3^q.toReal) * A) * k) := by
  obtain ⟨w,hw⟩ := choose_blocks hq hA H
  have hi : ∀ j < k, ∀ s, projected (H.c w (j+1)) (H.c w j) s ≤
      Fintype.card (Ω w) * A := by
    intro j hj s
    apply (projected_le hq _ _ _).trans
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun x _ => H.increment w j hj x)
  refine ⟨w,(successive_blocks hq _ _ _ (H.first w) (H.last w) hi hw).trans ?_⟩
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left hk'
    (by positivity : 0 ≤ (Fintype.card (Ω w) : ℝ) * A)]

end Centers

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The two unproved center estimates, stated on the actual arrays. Each
width is allowed a separate subsequence. -/
def CenterEstimates (F : Mixed p → SeqSpace q) : Prop :=
  ∀ t r η : ℝ, 0 < t → 0 < r → 0 < η →
    (∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) →
    ∃ A : ℝ, 0 < A ∧ ∀ (R S : ℝ), 1 ≤ R → 0 < S → S ≤ 2*t^2 →
      ∀ (d k n : ℕ), 0 < d → d ≤ 2 * R^p.toReal → R^2 ≤ k → 0 < n →
        ∃ m : Fin k → ℕ → ℕ, (∀ i u, 0 < m i u ∧ Even (m i u) ∧ n ∣ m i u) ∧
          Nonempty (Centers (Ω := fun w => Cube (Grid d (fun i => m i (w i.val))))
            (fun _ g => F (array p S _ g)) k A)

theorem blocks_of_centers {F : Mixed p → SeqSpace q} (hq : 0 < q.toReal)
    (h : CenterEstimates F) : BlockEstimate F q.toReal := by
  intro t r η ht hr hη hn
  obtain ⟨A,hA,hc⟩ := h t r η ht hr hη hn
  refine ⟨(2 + 3 * 3^q.toReal) * A,by positivity,?_⟩
  intro R S hR hS hS' d k n hd hd' hk hn'
  obtain ⟨m,hm,⟨H⟩⟩ := hc R S hR hS hS' d k n hd hd' hk hn'
  have hk' : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hk
  obtain ⟨w,hw⟩ := linear_moment hq hA (by exact_mod_cast hk') H
  exact ⟨fun i => m i (w i.val),H.z,fun i => hm i _,hw⟩

end LpCoarse
