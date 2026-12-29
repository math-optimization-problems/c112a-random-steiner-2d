module

public import SMT2DUB.KruskalBase
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace SMT2DUB

open MeasureTheory Set Filter Topology
open scoped ENNReal


lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

lemma exp_neg_add_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  have ht : 0 ≤ x + x ^ 2 := by positivity
  have hexp : ∑ i ∈ Finset.range 3, (x + x ^ 2) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp (x + x ^ 2) :=
    Real.sum_le_exp_of_nonneg ht 3
  have hexp' : 1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2 ≤ Real.exp (x + x ^ 2) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hexp
    norm_num [Nat.factorial] at hexp
    linarith
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    have hdiff : (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) - 1 =
        (x ^ 2 / 2) * (1 - x - x ^ 2 - x ^ 3) := by ring
    have hrem : 0 ≤ 1 - x - x ^ 2 - x ^ 3 := by nlinarith
    have hsq : 0 ≤ x ^ 2 / 2 := by positivity
    nlinarith
  have hprod : 1 ≤ (1 - x) * Real.exp (x + x ^ 2) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hexp' (by linarith))
  have hpos : 0 < Real.exp (x + x ^ 2) := Real.exp_pos _
  have heq : Real.exp (-x - x ^ 2) = (Real.exp (x + x ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [heq]
  exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith)

lemma pow_sub_pow_mono {m : ℕ} {x y b : ℝ} (hb : 0 ≤ b) (hbx : b ≤ x) (hxy : x ≤ y) :
    x ^ m - (x - b) ^ m ≤ y ^ m - (y - b) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hx0 : 0 ≤ x := le_trans hb hbx
    have hy0 : 0 ≤ y := le_trans hx0 hxy
    have hxb : 0 ≤ x - b := sub_nonneg.mpr hbx
    have hyb : 0 ≤ y - b := sub_nonneg.mpr (le_trans hbx hxy)
    have hdiff1 : y ^ (k + 1) - (y - b) ^ (k + 1) =
        b * y ^ k + (y - b) * (y ^ k - (y - b) ^ k) := by ring
    have hdiff2 : x ^ (k + 1) - (x - b) ^ (k + 1) =
        b * x ^ k + (x - b) * (x ^ k - (x - b) ^ k) := by ring
    rw [hdiff1, hdiff2]
    have h1 : b * x ^ k ≤ b * y ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy k) hb
    have h2 : 0 ≤ x ^ k - (x - b) ^ k :=
      sub_nonneg.mpr (pow_le_pow_left₀ hxb (by linarith) k)
    have h3 : (x - b) * (x ^ k - (x - b) ^ k) ≤ (y - b) * (y ^ k - (y - b) ^ k) :=
      mul_le_mul (by linarith) ih h2 hyb
    linarith

lemma sqrt_one_sub_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 - t ^ 2) ≤ 1 - t ^ 2 / 2 := by
  have h1 : 0 ≤ 1 - t ^ 2 / 2 := by nlinarith
  rw [Real.sqrt_le_left h1]
  nlinarith [sq_nonneg (t ^ 2)]

lemma poly_cap_mono {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1) :
    2 * u₁ - u₁ ^ 3 / 3 ≤ 2 * u₂ - u₂ ^ 3 / 3 := by
  have hfac : (2 * u₂ - u₂ ^ 3 / 3) - (2 * u₁ - u₁ ^ 3 / 3) =
      (u₂ - u₁) * (2 - (u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2) / 3) := by ring
  have hbr : 0 ≤ 2 - (u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2) / 3 := by nlinarith
  have hd : 0 ≤ u₂ - u₁ := sub_nonneg.mpr hle
  nlinarith


lemma unitSquareMeasure_eq_restrict :
    unitSquareMeasure = (volume.prod volume).restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  unfold unitSquareMeasure
  exact Measure.prod_restrict (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)

lemma unitSquareMeasure_apply_of_subset {S : Set (ℝ × ℝ)}
    (hSm : MeasurableSet S) (hsub : S ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    unitSquareMeasure S = (volume.prod volume) S := by
  rw [unitSquareMeasure_eq_restrict, Measure.restrict_apply hSm, inter_eq_left.mpr hsub]

lemma unitSquareMeasure_Ioo_prod_Ioo {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ c) (_hcd : c ≤ d) (hd : d ≤ 1) :
    unitSquareMeasure (Ioo a b ×ˢ Ioo c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  rw [unitSquareMeasure_apply_of_subset (measurableSet_Ioo.prod measurableSet_Ioo) hsub,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

lemma unitSquareMeasure_Ioc_prod_Ioc {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ c) (_hcd : c ≤ d) (hd : d ≤ 1) :
    unitSquareMeasure (Ioc a b ×ˢ Ioc c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  rw [unitSquareMeasure_apply_of_subset (measurableSet_Ioc.prod measurableSet_Ioc) hsub,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

lemma unitSquareMeasure_Ioc_prod_Ico {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 ≤ c) (_hcd : c ≤ d) (hd : d ≤ 1) :
    unitSquareMeasure (Ioc a b ×ˢ Ico c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  have hsub : Ioc a b ×ˢ Ico c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  rw [unitSquareMeasure_apply_of_subset (measurableSet_Ioc.prod measurableSet_Ico) hsub,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Ico,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

def interiorSquare (r : ℝ) : Set (ℝ × ℝ) :=
  Icc (2 * r) (1 - 2 * r) ×ˢ Icc (2 * r) (1 - 2 * r)

lemma measurableSet_interiorSquare (r : ℝ) : MeasurableSet (interiorSquare r) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma unitSquareMeasure_compl_interiorSquare_le {r : ℝ} (hr : 0 ≤ r) (hr4 : 4 * r ≤ 1) :
    unitSquareMeasure (interiorSquare r)ᶜ ≤ ENNReal.ofReal (8 * r) := by
  have hsub : interiorSquare r ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hmin : unitSquareMeasure (interiorSquare r) = ENNReal.ofReal ((1 - 4 * r) * (1 - 4 * r)) := by
    rw [unitSquareMeasure_apply_of_subset (measurableSet_interiorSquare r) hsub,
      interiorSquare, Measure.prod_prod, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  rw [measure_compl (measurableSet_interiorSquare r) (measure_ne_top _ _), measure_univ, hmin]
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub _ (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

def leftHalfDisk (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 < p.1 ∧ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ r ^ 2}

def leftCapClosed (p : ℝ × ℝ) (r u : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ≤ p.1 + r * u ∧ (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ r ^ 2}

lemma measurableSet_leftHalfDisk (p : ℝ × ℝ) (r : ℝ) : MeasurableSet (leftHalfDisk p r) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 < p.1} :=
    measurableSet_lt measurable_fst measurable_const
  have h2 : MeasurableSet {q : ℝ × ℝ | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ r ^ 2} :=
    measurableSet_le
      ((((measurable_fst.sub measurable_const).pow_const 2).add
        ((measurable_snd.sub measurable_const).pow_const 2))) measurable_const
  exact h1.inter h2

lemma measurableSet_leftCapClosed (p : ℝ × ℝ) (r u : ℝ) : MeasurableSet (leftCapClosed p r u) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ p.1 + r * u} :=
    measurableSet_le measurable_fst measurable_const
  have h2 : MeasurableSet {q : ℝ × ℝ | (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ r ^ 2} :=
    measurableSet_le
      ((((measurable_fst.sub measurable_const).pow_const 2).add
        ((measurable_snd.sub measurable_const).pow_const 2))) measurable_const
  exact h1.inter h2

lemma leftHalfDisk_subset_unitSquare {p : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (hp : p ∈ interiorSquare r) :
    leftHalfDisk p r ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro q hq
  have hx : (q.1 - p.1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (q.2 - p.2), hq.2]
  have hy : (q.2 - p.2) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (q.1 - p.1), hq.2]
  have hxabs : -r ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ r := abs_le.mp (abs_le_of_sq_le_sq hx hr)
  have hyabs : -r ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ r := abs_le.mp (abs_le_of_sq_le_sq hy hr)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

lemma leftCapClosed_subset_unitSquare {p : ℝ × ℝ} {r u : ℝ} (hr : 0 ≤ r) (hp : p ∈ interiorSquare r) :
    leftCapClosed p r u ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  intro q hq
  have hx : (q.1 - p.1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (q.2 - p.2), hq.2]
  have hy : (q.2 - p.2) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (q.1 - p.1), hq.2]
  have hxabs : -r ≤ q.1 - p.1 ∧ q.1 - p.1 ≤ r := abs_le.mp (abs_le_of_sq_le_sq hx hr)
  have hyabs : -r ≤ q.2 - p.2 ∧ q.2 - p.2 ≤ r := abs_le.mp (abs_le_of_sq_le_sq hy hr)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

private lemma slice_disk_volume (p : ℝ × ℝ) {r x : ℝ} (_hr : 0 ≤ r) :
    volume {y : ℝ | (x - p.1) ^ 2 + (y - p.2) ^ 2 ≤ r ^ 2} =
      if (x - p.1) ^ 2 ≤ r ^ 2 then ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2)) else 0 := by
  split_ifs with h
  · have hnn : 0 ≤ r ^ 2 - (x - p.1) ^ 2 := sub_nonneg.mpr h
    let s := Real.sqrt (r ^ 2 - (x - p.1) ^ 2)
    have hset : {y : ℝ | (x - p.1) ^ 2 + (y - p.2) ^ 2 ≤ r ^ 2} = Icc (p.2 - s) (p.2 + s) := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_Icc]
      constructor
      · intro hy
        have hsq : (y - p.2) ^ 2 ≤ s ^ 2 := by
          rw [Real.sq_sqrt hnn]; linarith
        have hab : -s ≤ y - p.2 ∧ y - p.2 ≤ s := abs_le.mp (abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _))
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        have hsq : (y - p.2) ^ 2 ≤ s ^ 2 := by nlinarith
        rw [Real.sq_sqrt hnn] at hsq
        linarith
    rw [hset, Real.volume_Icc]
    congr 1; ring
  · have hempty : {y : ℝ | (x - p.1) ^ 2 + (y - p.2) ^ 2 ≤ r ^ 2} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      nlinarith [sq_nonneg (y - p.2)]
    rw [hempty, measure_empty]

private lemma integral_sqrt_one_sub_sq_Icc_neg_one_zero :
    ∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2) = Real.pi / 4 := by
  have h1 : ∫ t in (-1 : ℝ)..0, Real.sqrt (1 - t ^ 2) = ∫ t in (0 : ℝ)..1, Real.sqrt (1 - t ^ 2) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := fun t => Real.sqrt (1 - t ^ 2))
    simpa [neg_sq] using h.symm
  have hcont : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).sqrt
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) 0) (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [integral_sqrt_one_sub_sq] at hadd
  linarith

private lemma integral_two_sqrt_r_sq_sub (p1 : ℝ) {r a b : ℝ} (hr : 0 < r) :
    ∫ x in (p1 + r * a)..(p1 + r * b), (2 * Real.sqrt (r ^ 2 - (x - p1) ^ 2)) =
      2 * r ^ 2 * ∫ t in a..b, Real.sqrt (1 - t ^ 2) := by
  have hsub := intervalIntegral.integral_comp_sub_right (a := p1 + r * a) (b := p1 + r * b)
    (f := fun z => 2 * Real.sqrt (r ^ 2 - z ^ 2)) p1
  have h0 : ∫ x in (p1 + r * a)..(p1 + r * b), (2 * Real.sqrt (r ^ 2 - (x - p1) ^ 2)) =
      ∫ z in (r * a)..(r * b), (2 * Real.sqrt (r ^ 2 - z ^ 2)) := by
    simpa [add_sub_cancel_left] using hsub
  rw [h0]
  have hmul := intervalIntegral.integral_comp_mul_left (a := a) (b := b)
    (f := fun z => 2 * Real.sqrt (r ^ 2 - z ^ 2)) (ne_of_gt hr)
  rw [smul_eq_mul] at hmul
  have heq_int : ∫ z in (r * a)..(r * b), (2 * Real.sqrt (r ^ 2 - z ^ 2)) =
      r * ∫ t in a..b, (2 * Real.sqrt (r ^ 2 - (r * t) ^ 2)) := by
    have hinv : r * (r⁻¹ * ∫ z in (r * a)..(r * b), (2 * Real.sqrt (r ^ 2 - z ^ 2))) =
        ∫ z in (r * a)..(r * b), (2 * Real.sqrt (r ^ 2 - z ^ 2)) := by
      field_simp [ne_of_gt hr]
    rw [← hinv, ← hmul]
  rw [heq_int]
  have hpt : ∀ t : ℝ, 2 * Real.sqrt (r ^ 2 - (r * t) ^ 2) = 2 * r * Real.sqrt (1 - t ^ 2) := by
    intro t
    have : r ^ 2 - (r * t) ^ 2 = r ^ 2 * (1 - t ^ 2) := by ring
    rw [this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq (le_of_lt hr)]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma unitSquareMeasure_leftHalfDisk {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hp : p ∈ interiorSquare r) :
    unitSquareMeasure (leftHalfDisk p r) = ENNReal.ofReal ((Real.pi / 2) * r ^ 2) := by
  rw [unitSquareMeasure_apply_of_subset (measurableSet_leftHalfDisk p r)
      (leftHalfDisk_subset_unitSquare (le_of_lt hr) hp),
    Measure.prod_apply (measurableSet_leftHalfDisk p r)]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' leftHalfDisk p r) =
      (Ioo (p.1 - r) p.1).indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2))) x := by
    intro x
    by_cases hx : x < p.1
    · have hpre : Prod.mk x ⁻¹' leftHalfDisk p r = {y : ℝ | (x - p.1) ^ 2 + (y - p.2) ^ 2 ≤ r ^ 2} := by
        ext y; simp [leftHalfDisk, hx]
      rw [hpre, slice_disk_volume p (le_of_lt hr)]
      by_cases hxr : p.1 - r < x
      · have hsq : (x - p.1) ^ 2 ≤ r ^ 2 := by nlinarith
        have hmem : x ∈ Ioo (p.1 - r) p.1 := ⟨hxr, hx⟩
        simp [hsq, hmem]
      · have hnot : x ∉ Ioo (p.1 - r) p.1 := fun hm => hxr hm.1
        simp only [indicator_of_notMem hnot]
        split_ifs with hsq
        · have heq : x = p.1 - r := by nlinarith
          subst heq; simp
        · rfl
    · have hpre : Prod.mk x ⁻¹' leftHalfDisk p r = ∅ := by
        ext y; simp [leftHalfDisk, hx]
      have hnot : x ∉ Ioo (p.1 - r) p.1 := fun hm => hx hm.2
      rw [hpre, measure_empty, indicator_of_notMem hnot]
  have hae : (fun x => volume (Prod.mk x ⁻¹' leftHalfDisk p r)) =ᵐ[volume]
      (Ioo (p.1 - r) p.1).indicator (fun x => ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2))) :=
    Filter.Eventually.of_forall hslice
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioo]
  have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2)) :=
    continuous_const.mul ((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt)
  have hint : IntegrableOn (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2)) (Ioo (p.1 - r) p.1) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : p.1 - r ≤ p.1)]
  have hmul := integral_two_sqrt_r_sq_sub p.1 hr (a := -1) (b := 0)
  simp only [mul_neg, mul_one, mul_zero, add_zero, ← sub_eq_add_neg] at hmul
  rw [hmul, integral_sqrt_one_sub_sq_Icc_neg_one_zero]
  congr 1; ring

lemma unitSquareMeasure_leftCapClosed_le {p : ℝ × ℝ} {r u : ℝ} (hr : 0 < r)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp : p ∈ interiorSquare r) :
    unitSquareMeasure (leftCapClosed p r u) ≤
      ENNReal.ofReal (r ^ 2 * (Real.pi / 2 + 2 * u - u ^ 3 / 3)) := by
  rw [unitSquareMeasure_apply_of_subset (measurableSet_leftCapClosed p r u)
      (leftCapClosed_subset_unitSquare (le_of_lt hr) hp),
    Measure.prod_apply (measurableSet_leftCapClosed p r u)]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' leftCapClosed p r u) ≤
      (Ioc (p.1 - r) (p.1 + r * u)).indicator
        (fun x => ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2))) x := by
    intro x
    by_cases hx : x ≤ p.1 + r * u
    · have hpre : Prod.mk x ⁻¹' leftCapClosed p r u = {y : ℝ | (x - p.1) ^ 2 + (y - p.2) ^ 2 ≤ r ^ 2} := by
        ext y; simp [leftCapClosed, hx]
      rw [hpre, slice_disk_volume p (le_of_lt hr)]
      by_cases hxr : p.1 - r < x
      · have hmem : x ∈ Ioc (p.1 - r) (p.1 + r * u) := ⟨hxr, hx⟩
        simp only [indicator_of_mem hmem]
        split_ifs
        · exact le_rfl
        · exact bot_le
      · have hnot : x ∉ Ioc (p.1 - r) (p.1 + r * u) := fun hm => hxr hm.1
        simp only [indicator_of_notMem hnot]
        split_ifs with hsq
        · have heq : x = p.1 - r := by nlinarith
          subst heq; simp
        · exact le_rfl
    · have hpre : Prod.mk x ⁻¹' leftCapClosed p r u = ∅ := by
        ext y; simp [leftCapClosed, hx]
      rw [hpre, measure_empty]; exact bot_le
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2)) :=
    continuous_const.mul ((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt)
  have hint : IntegrableOn (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - (x - p.1) ^ 2))
      (Ioc (p.1 - r) (p.1 + r * u)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hle : p.1 - r ≤ p.1 + r * u := by nlinarith
  rw [← intervalIntegral.integral_of_le hle]
  have hmul := integral_two_sqrt_r_sq_sub p.1 hr (a := -1) (b := u)
  simp only [mul_neg, mul_one, ← sub_eq_add_neg] at hmul
  rw [hmul]
  have hcont2 : Continuous (fun t : ℝ => Real.sqrt (1 - t ^ 2)) :=
    (continuous_const.sub (continuous_pow 2)).sqrt
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := volume) (-1) 0) (hcont2.intervalIntegrable (μ := volume) 0 u),
    integral_sqrt_one_sub_sq_Icc_neg_one_zero]
  have hcap : ∫ t in (0 : ℝ)..u, Real.sqrt (1 - t ^ 2) ≤ u - u ^ 3 / 6 := by
    have hpoly_int : ∫ t in (0 : ℝ)..u, (1 - t ^ 2 / 2 : ℝ) = u - u ^ 3 / 6 := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt (fun x : ℝ => x - x ^ 3 / 6) (1 - t ^ 2 / 2) t := by
        intro t _
        have h1' : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
        have h2' : HasDerivAt (fun x : ℝ => x ^ 3 / 6) ((3 * t ^ 2) / 6) t := by
          simpa using (hasDerivAt_pow 3 t).div_const 6
        convert h1'.sub h2' using 1; ring
      have hci : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2 / 2 : ℝ)) volume 0 u :=
        (continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable (μ := volume) 0 u
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hci]
      ring
    rw [← hpoly_int]
    refine intervalIntegral.integral_mono_on hu0 (hcont2.intervalIntegrable (μ := volume) 0 u)
      ((continuous_const.sub ((continuous_pow 2).div_const 2)).intervalIntegrable (μ := volume) 0 u) ?_
    intro t ht
    exact sqrt_one_sub_sq_le ht.1 (le_trans ht.2 hu1)
  nlinarith [sq_nonneg r]


lemma integrableOn_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => (2 / b) * Real.exp (-(b / 2) * x ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by linarith : 0 < b / 2)).const_mul (2 / b)).integrableOn
  refine Integrable.mono' hbase ?_ ?_
  · exact ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : b / 2 * x ^ 2 ≤ Real.exp (b / 2 * x ^ 2) := by
      linarith [Real.add_one_le_exp (b / 2 * x ^ 2)]
    have h2 : Real.exp (-b * x ^ 2) = Real.exp (-(b / 2) * x ^ 2) * (Real.exp (b / 2 * x ^ 2))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    have hpos : 0 < Real.exp (b / 2 * x ^ 2) := Real.exp_pos _
    have h3 : x ^ 2 * (Real.exp (b / 2 * x ^ 2))⁻¹ ≤ 2 / b := by
      rw [mul_inv_le_iff₀ hpos]
      have : x ^ 2 = (2 / b) * (b / 2 * x ^ 2) := by field_simp [ne_of_gt hb]
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hb)]
    rw [h2, ← mul_assoc, mul_comm (x ^ 2) (Real.exp (-(b / 2) * x ^ 2)), mul_assoc]
    calc Real.exp (-(b / 2) * x ^ 2) * (x ^ 2 * (Real.exp (b / 2 * x ^ 2))⁻¹)
        ≤ Real.exp (-(b / 2) * x ^ 2) * (2 / b) :=
          mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.exp_pos _))
      _ = (2 / b) * Real.exp (-(b / 2) * x ^ 2) := mul_comm _ _

lemma integral_sq_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      Real.sqrt Real.pi / (4 * b * Real.sqrt b) := by
  let f : ℝ → ℝ := fun x => -(x / (2 * b)) * Real.exp (-b * x ^ 2)
  let f' : ℝ → ℝ := fun x => (x ^ 2 - 1 / (2 * b)) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -(t / (2 * b))) (-(1 / (2 * b))) x := by
      have h1a := ((hasDerivAt_id x).div_const (2 * b)).neg
      exact h1a
    have h2 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2)) (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x :=
      h2.exp
    convert h1.mul h3 using 1
    dsimp only [f']
    field_simp [ne_of_gt hb]
    ring
  have hf'int : IntegrableOn f' (Ioi 0) := by
    have h1 := integrableOn_sq_mul_exp_neg_mul_sq hb
    have h2 : IntegrableOn (fun x : ℝ => (1 / (2 * b)) * Real.exp (-b * x ^ 2)) (Ioi 0) :=
      ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b))).integrableOn
    have heq : f' = fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
      funext x; dsimp only [f']; ring
    rw [heq]; exact h1.sub h2
  have htend : Tendsto f atTop (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ => -f x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ => 1 / (2 * b ^ 2 * x)) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hnn : 0 ≤ -f x := by
          dsimp only [f]; rw [neg_mul, neg_neg]; positivity
        rw [Real.norm_of_nonneg hnn]
        have h1 : b * x ^ 2 ≤ Real.exp (b * x ^ 2) := by linarith [Real.add_one_le_exp (b * x ^ 2)]
        have hinv : Real.exp (-b * x ^ 2) ≤ (b * x ^ 2)⁻¹ := by
          rw [show -b * x ^ 2 = -(b * x ^ 2) by ring, Real.exp_neg]
          exact inv_anti₀ (by positivity) h1
        dsimp only [f]
        rw [neg_mul, neg_neg]
        calc x / (2 * b) * Real.exp (-b * x ^ 2)
            ≤ x / (2 * b) * (b * x ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 1 / (2 * b ^ 2 * x) := by field_simp [ne_of_gt hb, ne_of_gt hx]
      · have hmul : Tendsto (fun x : ℝ => 2 * b ^ 2 * x) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_id
        exact (tendsto_inv_atTop_zero.comp hmul).congr fun x => by simp [one_div]
    simpa using hneg.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int htend
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  have h1 := integrableOn_sq_mul_exp_neg_mul_sq hb
  have h2 : IntegrableOn (fun x : ℝ => (1 / (2 * b)) * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b))).integrableOn
  have hsub : ∫ x in Ioi (0 : ℝ), f' x =
      (∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2)) -
        ∫ x in Ioi (0 : ℝ), (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
    have heq : f' = fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by
      funext x; dsimp only [f']; ring
    rw [heq]; exact integral_sub h1 h2
  rw [hsub, integral_const_mul, integral_gaussian_Ioi] at hftc
  have hsq : Real.sqrt (Real.pi / b) = Real.sqrt Real.pi / Real.sqrt b :=
    Real.sqrt_div (le_of_lt Real.pi_pos) b
  rw [hsq] at hftc
  have hsqb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
  have hne : b ≠ 0 := ne_of_gt hb
  have hval : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      1 / (2 * b) * (Real.sqrt Real.pi / Real.sqrt b / 2) := by linarith
  rw [hval]
  field_simp [hne, hsqb]
  ring

lemma integral_sq_mul_exp_neg_mul_sq_tail_le {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) :
    ∫ x in Ioi L, x ^ 2 * Real.exp (-b * x ^ 2) ≤
      Real.exp (-(b / 2) * L ^ 2) * (Real.sqrt Real.pi / (4 * (b / 2) * Real.sqrt (b / 2))) := by
  have hb2 : 0 < b / 2 := by linarith
  have hint1 : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Ioi L) :=
    (integrableOn_sq_mul_exp_neg_mul_sq hb).mono_set (Ioi_subset_Ioi hL)
  have hint2 : IntegrableOn (fun x : ℝ => Real.exp (-(b / 2) * L ^ 2) * (x ^ 2 * Real.exp (-(b / 2) * x ^ 2))) (Ioi L) :=
    ((integrableOn_sq_mul_exp_neg_mul_sq hb2).mono_set (Ioi_subset_Ioi hL)).const_mul _
  have hpt : ∀ x ∈ Ioi L,
      x ^ 2 * Real.exp (-b * x ^ 2) ≤
        Real.exp (-(b / 2) * L ^ 2) * (x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) := by
    intro x hx
    have hLx : L ^ 2 ≤ x ^ 2 := by nlinarith [mem_Ioi.mp hx]
    have hexp : Real.exp (-b * x ^ 2) ≤ Real.exp (-(b / 2) * L ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc x ^ 2 * Real.exp (-b * x ^ 2)
        ≤ x ^ 2 * (Real.exp (-(b / 2) * L ^ 2) * Real.exp (-(b / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg x)
      _ = Real.exp (-(b / 2) * L ^ 2) * (x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) := by ring
  calc ∫ x in Ioi L, x ^ 2 * Real.exp (-b * x ^ 2)
      ≤ ∫ x in Ioi L, Real.exp (-(b / 2) * L ^ 2) * (x ^ 2 * Real.exp (-(b / 2) * x ^ 2)) :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpt
    _ = Real.exp (-(b / 2) * L ^ 2) * ∫ x in Ioi L, x ^ 2 * Real.exp (-(b / 2) * x ^ 2) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-(b / 2) * L ^ 2) * ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-(b / 2) * x ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        exact setIntegral_mono_set (integrableOn_sq_mul_exp_neg_mul_sq hb2)
          (Filter.Eventually.of_forall fun x => by positivity)
          (Filter.Eventually.of_forall fun _ hx => Ioi_subset_Ioi hL hx)
    _ = Real.exp (-(b / 2) * L ^ 2) * (Real.sqrt Real.pi / (4 * (b / 2) * Real.sqrt (b / 2))) := by
        rw [integral_sq_mul_exp_neg_mul_sq_Ioi hb2]

lemma integral_sq_mul_exp_neg_mul_sq_Ioc_ge {b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L) :
    Real.sqrt Real.pi / (4 * b * Real.sqrt b) -
      Real.exp (-(b / 2) * L ^ 2) * (Real.sqrt Real.pi / (4 * (b / 2) * Real.sqrt (b / 2))) ≤
      ∫ x in Ioc (0 : ℝ) L, x ^ 2 * Real.exp (-b * x ^ 2) := by
  have hunion : Ioi (0 : ℝ) = Ioc 0 L ∪ Ioi L := (Ioc_union_Ioi_eq_Ioi hL).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi L) := Ioc_disjoint_Ioi_same
  have hint : IntegrableOn (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    integrableOn_sq_mul_exp_neg_mul_sq hb
  have hsplit : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      (∫ x in Ioc (0 : ℝ) L, x ^ 2 * Real.exp (-b * x ^ 2)) +
        ∫ x in Ioi L, x ^ 2 * Real.exp (-b * x ^ 2) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hL))]
  rw [integral_sq_mul_exp_neg_mul_sq_Ioi hb] at hsplit
  linarith [integral_sq_mul_exp_neg_mul_sq_tail_le hb hL]

end SMT2DUB
