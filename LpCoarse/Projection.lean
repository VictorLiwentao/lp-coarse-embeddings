module

public import LpCoarse.Concentration
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
Concentration of a fixed finite projection, via a finite cover, the weighted
Hamming-distance estimate and recentering at the actual conditional average.
The compact set and the local modulus are fixed before the cube is chosen.
-/

@[expose] public section
noncomputable section

namespace LpCoarse
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {q η δ D : ℝ}
  {Y : Type*} [MetricSpace Y]

/-- If an observable has a dense fiber near a reference point, its q-moment
around this point is small once the squared Hamming weights sum to little. -/
theorem fiber_moment (hq : 0 < q) (hη : 0 < η) (hδ : 0 < δ) (hD : 0 < D)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (f : Cube I → Y) (a : Y)
    (hb : ∀ x, dist (f x) a ≤ D)
    (hloc : ∀ x y, hamming c x y ≤ δ → dist (f x) (f y) ≤ η)
    (E : Finset (Cube I)) {θ : ℝ} (hθ : 0 < θ)
    (hd : θ * Fintype.card (Cube I) ≤ E.card)
    (he : ∀ x ∈ E, dist (f x) a ≤ η)
    (hsmall : (∑ i, c i ^ 2) / 4 ≤ θ * (δ / D^q)^2) :
    ∑ x, dist (f x) a ^ q ≤ Fintype.card (Cube I) * ((2*η)^q + 1) := by
  have hN : 0 < (Fintype.card (Cube I) : ℝ) := by positivity
  have hE : E.Nonempty := card_pos.mp (by exact_mod_cast ((mul_pos hθ hN).trans_le hd))
  let u := toSet c E hE
  have hu : ∀ x, 0 ≤ u x := by
    intro x
    apply le_inf'
    intro y _
    apply sum_nonneg
    intro i _
    split
    · exact le_rfl
    · exact hc i
  have hmean : mean u ≤ δ / D^q := by
    have hm := le_of_mul_le_mul_left ((hamming_concentration c hc E hE θ hd).trans hsmall) hθ
    exact (sq_le_sq₀ (div_nonneg (sum_nonneg fun x _ => hu x) hN.le) (by positivity)).mp hm
  have hw : ∀ x, dist (f x) a ^ q ≤ (2*η)^q + (D^q / δ) * u x := by
    intro x
    rcases le_total (u x) δ with h|h
    · obtain ⟨y,hy,hy'⟩ := exists_mem_eq_inf' hE (hamming c x)
      have hh : hamming c x y ≤ δ := hy'.symm.le.trans h
      have hxy : dist (f x) a ≤ 2*η := by
        linarith [dist_triangle (f x) (f y) a, he y hy, hloc x y hh]
      exact (Real.rpow_le_rpow dist_nonneg hxy hq.le).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (hu x)))
    · apply le_add_of_nonneg_of_le (by positivity)
      exact (Real.rpow_le_rpow dist_nonneg (hb x) hq.le).trans
        (by simpa [hδ.ne'] using
          mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D^q/δ))
  apply (sum_le_sum (s := univ) (fun x _ => hw x)).trans
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,mul_add,mul_one]
  apply add_le_add_right
  have hsum := (div_le_iff₀ hN).mp hmean
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ D^q / δ)).trans
  apply le_of_eq
  field_simp

section Average

variable {G : Type} [Fintype G] [Nonempty G]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def average (f : G → V) : V := ∑ x, (Fintype.card G : ℝ)⁻¹ • f x

theorem average_le (hq : 1 ≤ q) (f : G → V) (a : V) :
    Fintype.card G * dist (average f) a ^ q ≤ ∑ x, dist (f x) a ^ q := by
  let w := (Fintype.card G : ℝ)⁻¹
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  have hw : 0 < w := by unfold w; positivity
  have h1 : ∑ _ : G, w = 1 := by simp [w,hn.ne']
  have h2 : average f - a = ∑ x, w • (f x - a) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,h1,one_smul]
    rfl
  have h3 : dist (average f) a ≤ ∑ x, w * dist (f x) a := by
    rw [dist_eq_norm,h2]
    apply (norm_sum_le _ _).trans
    simp [norm_smul,abs_of_pos hw,dist_eq_norm]
  have h4 := (Real.rpow_le_rpow dist_nonneg h3 (by linarith : 0 ≤ q)).trans
    (Real.rpow_arith_mean_le_arith_mean_rpow univ (fun _ => w)
      (fun x => dist (f x) a) (fun _ _ => hw.le) h1 (fun _ _ => dist_nonneg) hq)
  rw [← mul_sum] at h4
  apply (mul_le_mul_of_nonneg_left h4 hn.le).trans
  simp [w,hn.ne']

theorem recenter (hq : 1 ≤ q) (f : G → V) (a : V) :
    ∑ x, dist (f x) (average f) ^ q ≤
      2^q * (2 * ∑ x, dist (f x) a ^ q) := by
  have he : ∀ x, dist (f x) (average f) ^ q ≤
      2^q * (dist (f x) a ^ q + dist (average f) a ^ q) := by
    intro x
    let u := dist (f x) a
    let v := dist (average f) a
    have h : dist (f x) (average f) ≤ 2 * max u v := by
      have hh : dist (f x) (average f) ≤ u + v := dist_triangle_right _ _ _
      linarith [le_max_left u v,le_max_right u v]
    apply (Real.rpow_le_rpow dist_nonneg h (by linarith : 0 ≤ q)).trans
    rw [Real.mul_rpow (by positivity) (dist_nonneg.trans (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases max_choice u v with h'|h'
    · rw [h']
      exact le_add_of_nonneg_right (by positivity)
    · rw [h']
      exact le_add_of_nonneg_left (by positivity)
  apply (sum_le_sum (s := univ) (fun x _ => he x)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [average_le hq f a]


/-- A compact-range observable of arbitrarily many unbiased signs concentrates
around its actual mean. The final moment bound depends only on the local
modulus and q. The required smallness threshold may depend on the compact set. -/
theorem compact_projection (hq : 1 ≤ q) (hη : 0 < η) (hδ : 0 < δ)
    (K : Set V) (hK : IsCompact K) (h0 : K.Nonempty) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (c : I → ℝ),
      (∀ i, 0 ≤ c i) → (∑ i, c i^2) ≤ ρ →
      ∀ f : Cube I → V, (∀ x, f x ∈ K) →
      (∀ x y, hamming c x y ≤ δ → dist (f x) (f y) ≤ η) →
      (∑ x, dist (f x) (average f) ^ q) ≤
        Fintype.card (Cube I) * (2^q * (2 * ((2*η)^q + 1))) := by
  classical
  obtain ⟨T,hT,ht,hcover⟩ := hK.finite_cover_balls hη
  have hcover' : ∀ x ∈ K, ∃ a : T, dist x a.val ≤ η := by
    intro x hx
    obtain ⟨a,ha,hx'⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨⟨a,ha⟩,(Metric.mem_ball.mp hx').le⟩
  obtain ⟨x₀,hx₀⟩ := h0
  have : Nonempty T := (hcover' x₀ hx₀).nonempty
  let _ := ht.fintype
  let θ := (Fintype.card T : ℝ)⁻¹
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp hK.isBounded
  have hD' : 0 < D + 1 := by linarith [dist_nonneg (x := x₀) (y := x₀),hD hx₀ hx₀]
  refine ⟨4 * (θ * (δ / (D+1)^q)^2),by positivity,?_⟩
  intro I _ _ c hc hsmall f hf hloc
  choose cover hcov using fun x => hcover' (f x) (hf x)
  have hN : 0 < (Fintype.card T : ℝ) := by positivity
  obtain ⟨a,ha⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card cover
    (b := θ * Fintype.card (Cube I)) (by
      rw [nsmul_eq_mul, ← mul_assoc, show (Fintype.card T : ℝ) * θ = 1
        from mul_inv_cancel₀ hN.ne', one_mul])
  have hbd : ∀ x, dist (f x) a.val ≤ D+1 :=
    fun x => (hD (hf x) (hT a.property)).trans (le_add_of_nonneg_right zero_le_one)
  have hh := fiber_moment (zero_lt_one.trans_le hq) hη hδ hD' c hc f a.val hbd hloc
    (univ.filter (fun x => cover x = a)) hθ ha
    (by
      intro x hx
      rw [← (mem_filter.mp hx).2]
      exact hcov x)
    (by linarith)
  apply (recenter hq f a.val).trans
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^q)]

end Average

end LpCoarse
