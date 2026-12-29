module

public import LpCoarse.HilbertSumGain
public import LpCoarse.CommonObstruction

/-! Theorem C, the sharp obstruction for a Hilbert summand.
The q-sum uses mathlib's WithLp q on pairs. The second summand is
an arbitrary real inner product space, with no separability assumption. -/

@[expose] public section
noncomputable section

namespace LpCoarse
open Kernel
open scoped ENNReal

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An upper control allowing arbitrary target universe. -/
lemma Kernel.bound {r η : ℝ} (hr : 0 < r)
    {Y : Type*} [MetricSpace Y] (F : Mixed p → Y)
    (hn : ∀ x y, dist x y ≤ r → dist (F x) (F y) ≤ η) (R : ℝ) :
    ∃ B : ℝ, ∀ x y, dist x y ≤ R → dist (F x) (F y) ≤ B := by
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
  have h (n : ℕ) : ∀ x y, dist x y ≤ 2^n * r → dist (F x) (F y) ≤ 2^n * η := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      intro x y hxy
      rw [pow_succ] at hxy ⊢
      have h1 : dist x (midpoint ℝ x y) ≤ 2^n * r := by
        rw [dist_left_midpoint]
        norm_num
        linarith
      have h2 : dist (midpoint ℝ x y) y ≤ 2^n * r := by
        rw [dist_midpoint_right]
        norm_num
        linarith
      exact (dist_triangle _ (F (midpoint ℝ x y)) _).trans (by linarith [ih _ _ h1,ih _ _ h2])
  exact ⟨2^n * η,fun x y hxy => h n x y (hxy.trans ((div_lt_iff₀ hr).mp hn').le)⟩

/-- Sharp coefficient one on the mixed sequence source. -/
theorem mixed_hilbert_bound (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hg : 4 - 4/q.toReal < p.toReal) (F : Mixed p → WithLp q (SeqSpace q × H)) :
    kappaExact F ≤ oscillation F := by
  rw [obstruction_iff]
  rintro ⟨t,r,η,l,ht,hr,hη,hl,hn,hf⟩
  let U := fun x => (F x).fst
  let V := fun x => (F x).snd
  have hu (x y) (h : dist x y ≤ r) : dist (U x) (U y) ≤ η :=
    (WithLp.dist_fst_le _ _).trans (hn x y h)
  have hq' : 0 < q.toReal := by linarith
  obtain ⟨ε,hε,hε',hgap⟩ := gap_tolerance (Real.rpow_pos_of_pos hη q.toReal)
    (Real.rpow_lt_rpow hη.le hl hq')
  obtain ⟨A⟩ := sequence_signed hq ε hε
  let β := ((1-ε)*l^q.toReal - (1+ε)*η^q.toReal) / 4
  have hβ : 0 < β := by unfold β; positivity
  have hc : 0 < (1-ε)*l^q.toReal - (1+ε)*η^q.toReal - 2*β := by unfold β; linarith
  obtain ⟨T,hT⟩ := Kernel.bound hr F hn (max t r)
  have hv (x y) (h : dist x y ≤ max t r) : dist (V x) (V y) ≤ T :=
    (WithLp.dist_snd_le _ _).trans (hT x y h)
  obtain ⟨P,hP⟩ := uniform_power (T := T) hq' hβ
  obtain ⟨C,hC,htest⟩ := tests_of_blocks (by linarith)
    (blockEstimate (by linarith) (by linarith) U) t r η ht hr hη hu
  have hm := A.pos
  let a := A.M * (2*A.M*η^2*(1+C))
  have ha : 0 < a := by unfold a; positivity
  have hb := Kernel.size_pos P
  have hx := max_lt hg hp
  apply exponent_contradiction (B := C*C*(a+Kernel.size P)) hx (by positivity) hc
  intro N
  obtain ⟨R,hN,⟨S⟩⟩ := htest (max N 1)
  have hR := ((le_max_right _ _).trans hN.le : 1 ≤ R)
  have hR' := zero_lt_one.trans_le hR
  let D := Fin S.d
  let J := fun i => Fin (S.width i)
  have he : ∀ i, Even (Fintype.card (J i)) := by simpa [J] using S.even
  have hb' : ∀ i, mass (S.b i) = S.α * Fintype.card (J i) := by simpa [J] using S.count
  have hd := damping (D := D) (J := J) S.b he S.α S.pos S.half hb'
  have hα : 0 < 2/S.α := div_pos (by norm_num) S.pos
  have h1 := Pair.seq_gain hα hR' hq hη hd A (U ∘ S.x) S.z S.moment
    (fun w g => hu _ _ (S.near w g))
  have hsmall (x y) (h : dist x y ≤ r) :
      dist (U x) (U y)^q.toReal + dist (V x) (V y)^q.toReal ≤ η^q.toReal :=
    (sum_power hq' (F x) (F y)).ge.trans (Real.rpow_le_rpow dist_nonneg (hn x y h) hq'.le)
  have hlarge (x y) (h : dist x y = t) :
      l^q.toReal ≤ dist (U x) (U y)^q.toReal + dist (V x) (V y)^q.toReal :=
    (Real.rpow_le_rpow (hη.trans hl).le (hf x y h) hq'.le).trans_eq (sum_power hq' (F x) (F y))
  have hi := joint_gain hα hε hε' hd hP (U ∘ S.x) (V ∘ S.x)
    (fun w g => hsmall _ _ (S.near w g)) (fun i w g => hlarge _ _ (S.far i w g))
    (fun w g => hv _ _ ((S.near w g).trans (le_max_right _ _)))
    (fun i w g => hv _ _ ((S.far i w g).le.trans (le_max_left _ _))) h1
  simp only [D,Fintype.card_fin] at hi
  refine ⟨R,(le_max_left _ _).trans_lt hN,hR',Pair.merge ha hb hc hC hR S.order S.rate ?_⟩
  rw [show 4-4/q.toReal-2 = 2-4/q.toReal by ring,sub_self,Real.rpow_zero,mul_one]
  exact hi

/-- The interval version, including nonembedding in both categories. -/
theorem unitLp_hilbert_bound (hp : 2 < p.toReal) (hq : 2 < q.toReal)
    (hg : 4 - 4/q.toReal < p.toReal) (F : UnitLp p → WithLp q (SeqSpace q × H)) :
    kappaExact F ≤ oscillation F ∧ ¬ CoarseEmbedding F ∧ ¬ IsUniformEmbedding F := by
  obtain ⟨ι,hi⟩ := mixed_isometry hp
  have h := transfer hi F (mixed_hilbert_bound hp hq hg (F ∘ ι))
  exact ⟨h,no_coarse h,no_uniform h⟩

end LpCoarse
