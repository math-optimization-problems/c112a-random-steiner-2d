module

public import SMT2DUB.MeasureGeom
public import SMT2DUB.RectCert68
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace SMT2DUB

open Finset BigOperators MeasureTheory Set Filter Topology
open scoped ENNReal Classical


def RectEntry.iu (e : RectEntry) : Nat := match e with | (iu, _, _, _, _, _, _, _) => iu
def RectEntry.iv (e : RectEntry) : Nat := match e with | (_, iv, _, _, _, _, _, _) => iv
def RectEntry.ax0 (e : RectEntry) : Nat := match e with | (_, _, ax0, _, _, _, _, _) => ax0
def RectEntry.ax1 (e : RectEntry) : Nat := match e with | (_, _, _, ax1, _, _, _, _) => ax1
def RectEntry.y0 (e : RectEntry) : Nat := match e with | (_, _, _, _, y0, _, _, _) => y0
def RectEntry.y1 (e : RectEntry) : Nat := match e with | (_, _, _, _, _, y1, _, _) => y1
def RectEntry.pVal (e : RectEntry) : Nat := match e with | (_, _, _, _, _, _, p, _) => p
def RectEntry.qVal (e : RectEntry) : Nat := match e with | (_, _, _, _, _, _, _, q) => q

noncomputable def rectAval (e : RectEntry) : ℝ :=
  (rectAnum e.iu : ℝ) / (rectAden : ℝ)

noncomputable def rectBval (e : RectEntry) : ℝ :=
  (((e.ax0 - e.ax1 : Nat) : ℝ) * ((e.y1 - e.y0 : Nat) : ℝ)) / 57600

lemma rectCheckOne_extract {e : RectEntry} (h : rectCheckOne e = true) :
    e.iu < 12 ∧ e.iv < 12 ∧
    (e.iu + 1) * (e.iu + 1) + (e.iv + 1) * (e.iv + 1) ≤ 144 ∧
    e.ax1 < e.ax0 ∧ e.ax0 ≤ 480 ∧
    0 < e.y0 ∧ e.y0 < e.y1 ∧ e.y1 ≤ 480 ∧
    (e.iv + 1) * 20 ≤ e.y0 ∧
    57600 ≤ e.ax1 * e.ax1 + e.y0 * e.y0 ∧
    ((e.iu + 1) * 20 + e.ax0) * ((e.iu + 1) * 20 + e.ax0) +
      (e.y1 - e.iv * 20) * (e.y1 - e.iv * 20) ≤ 57600 ∧
    e.qVal < e.pVal ∧
    e.pVal * e.pVal * (rectAnum e.iu * rectAnum e.iu * rectAnum e.iu) ≤
      (10000000 * 10000000) * (rectAden * rectAden * rectAden) ∧
    (10000000 * 10000000) * (rectAden * rectAden * rectAden) ≤
      e.qVal * e.qVal *
        ((rectAnum e.iu + 180000 * ((e.ax0 - e.ax1) * (e.y1 - e.y0))) *
         (rectAnum e.iu + 180000 * ((e.ax0 - e.ax1) * (e.y1 - e.y0))) *
         (rectAnum e.iu + 180000 * ((e.ax0 - e.ax1) * (e.y1 - e.y0)))) := by
  rcases e with ⟨iu, iv, ax0, ax1, y0, y1, p, q⟩
  simp only [rectCheckOne, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

lemma rectAval_pos {e : RectEntry} (h : rectCheckOne e = true) : 0 < rectAval e := by
  have he := rectCheckOne_extract h
  have hiu : e.iu < 12 := he.1
  unfold rectAval rectAnum rectAden
  have hsub : (e.iu + 1) * (e.iu + 1) * (e.iu + 1) ≤ 864 * (e.iu + 1) := by
    have h12 : e.iu + 1 ≤ 12 := by omega
    calc (e.iu + 1) * (e.iu + 1) * (e.iu + 1)
        ≤ 12 * 12 * (e.iu + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h12 h12)
      _ ≤ 864 * (e.iu + 1) := Nat.mul_le_mul_right _ (by decide)
  have hpos : (0 : ℝ) < (3141593 * 5184 + 2000000 * (864 * (e.iu + 1) - (e.iu + 1) * (e.iu + 1) * (e.iu + 1)) : Nat) := by
    exact_mod_cast (by omega : 0 < 3141593 * 5184 + 2000000 * (864 * (e.iu + 1) - (e.iu + 1) * (e.iu + 1) * (e.iu + 1)))
  positivity

lemma rectAval_le_four {e : RectEntry} (h : rectCheckOne e = true) : rectAval e ≤ 4 := by
  have he := rectCheckOne_extract h
  have hiu : e.iu < 12 := he.1
  unfold rectAval rectAnum rectAden
  have hden : ((10368000000 : Nat) : ℝ) = 10368000000 := by norm_num
  rw [hden, div_le_iff₀ (by norm_num : (0 : ℝ) < 10368000000)]
  have hnat : 3141593 * 5184 + 2000000 * (864 * (e.iu + 1) - (e.iu + 1) * (e.iu + 1) * (e.iu + 1)) ≤
      4 * 10368000000 := by
    have h12 : e.iu + 1 ≤ 12 := by omega
    have h1 : 864 * (e.iu + 1) - (e.iu + 1) * (e.iu + 1) * (e.iu + 1) ≤ 864 * 12 := by omega
    omega
  exact_mod_cast hnat

lemma rectBval_pos {e : RectEntry} (h : rectCheckOne e = true) : 0 < rectBval e := by
  have he := rectCheckOne_extract h
  unfold rectBval
  have h1 : (0 : ℝ) < ((e.ax0 - e.ax1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < e.ax0 - e.ax1)
  have h2 : (0 : ℝ) < ((e.y1 - e.y0 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < e.y1 - e.y0)
  positivity

lemma rectBval_le_four {e : RectEntry} (h : rectCheckOne e = true) : rectBval e ≤ 4 := by
  have he := rectCheckOne_extract h
  unfold rectBval
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 57600)]
  have h1 : ((e.ax0 - e.ax1 : Nat) : ℝ) ≤ 480 := by exact_mod_cast (by omega : e.ax0 - e.ax1 ≤ 480)
  have h2 : ((e.y1 - e.y0 : Nat) : ℝ) ≤ 480 := by exact_mod_cast (by omega : e.y1 - e.y0 ≤ 480)
  nlinarith

lemma rectAval_ge_capFormula {e : RectEntry} (h : rectCheckOne e = true) :
    Real.pi / 2 + 2 * (((e.iu + 1 : Nat) : ℝ) / 12) -
      ((((e.iu + 1 : Nat) : ℝ) / 12) ^ 3) / 3 ≤ rectAval e := by
  have hiu : e.iu < 12 := (rectCheckOne_extract h).1
  have hpi : Real.pi < (3141593 : ℝ) / 1000000 := by have := Real.pi_lt_d6; linarith
  have hsub : (e.iu + 1) * (e.iu + 1) * (e.iu + 1) ≤ 864 * (e.iu + 1) := by
    have h12 : e.iu + 1 ≤ 12 := by omega
    calc (e.iu + 1) * (e.iu + 1) * (e.iu + 1)
        ≤ 12 * 12 * (e.iu + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul h12 h12)
      _ ≤ 864 * (e.iu + 1) := Nat.mul_le_mul_right _ (by decide)
  unfold rectAval rectAnum rectAden
  have hcast : ((3141593 * 5184 + 2000000 * (864 * (e.iu + 1) - (e.iu + 1) * (e.iu + 1) * (e.iu + 1)) : Nat) : ℝ) =
      3141593 * 5184 + 2000000 * (864 * ((e.iu + 1 : Nat) : ℝ) - ((e.iu + 1 : Nat) : ℝ) ^ 3) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    norm_num; ring
  have hden : ((10368000000 : Nat) : ℝ) = 10368000000 := by norm_num
  rw [hcast, hden]
  have hrhs : (3141593 * 5184 + 2000000 * (864 * ((e.iu + 1 : Nat) : ℝ) - ((e.iu + 1 : Nat) : ℝ) ^ 3)) / 10368000000 =
      (3141593 : ℝ) / 2000000 + 2 * (((e.iu + 1 : Nat) : ℝ) / 12) -
        ((((e.iu + 1 : Nat) : ℝ) / 12) ^ 3) / 3 := by ring
  rw [hrhs]
  have hpi2 : Real.pi / 2 ≤ (3141593 : ℝ) / 2000000 := by linarith
  exact sub_le_sub_right (add_le_add_left hpi2 _) _

private lemma rectStrictlySorted_pairwise :
    ∀ (prev : Nat) (L : List RectEntry), rectStrictlySorted prev L = true →
      (∀ e ∈ L, prev < 12 * e.iu + e.iv + 1) ∧
      L.Pairwise (fun a b => 12 * a.iu + a.iv + 1 < 12 * b.iu + b.iv + 1)
  | _, [], _ => ⟨fun _ h => absurd h (List.not_mem_nil), List.Pairwise.nil⟩
  | prev, (iu, iv, ax0, ax1, y0, y1, p, q) :: rest, h => by
    simp only [rectStrictlySorted, Bool.and_eq_true, Nat.blt_eq] at h
    rcases rectStrictlySorted_pairwise (12 * iu + iv + 1) rest h.2 with ⟨hall, hpw⟩
    refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨hall, hpw⟩⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h.1
    · exact lt_trans h.1 (hall e hmem)

lemma rectList68_key_inj {idx₁ idx₂ : Fin rectList68.length} (hne : idx₁ ≠ idx₂) :
    (rectList68.get idx₁).iu ≠ (rectList68.get idx₂).iu ∨
    (rectList68.get idx₁).iv ≠ (rectList68.get idx₂).iv := by
  have hpw := (rectStrictlySorted_pairwise 0 rectList68 thm_rect68_sorted).2
  rw [List.pairwise_iff_get] at hpw
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have hk := hpw idx₁ idx₂ hlt
    by_contra hcon; push Not at hcon
    rw [hcon.1, hcon.2] at hk; exact lt_irrefl _ hk
  · have hk := hpw idx₂ idx₁ hlt
    by_contra hcon; push Not at hcon
    rw [hcon.1, hcon.2] at hk; exact lt_irrefl _ hk

noncomputable def cellQ (p : ℝ × ℝ) (r : ℝ) (e : RectEntry) (sgn : Bool) : Set (ℝ × ℝ) :=
  if sgn then
    Ioc (p.1 + r * ((e.iu : ℝ) / 12)) (p.1 + r * (((e.iu + 1 : Nat) : ℝ) / 12)) ×ˢ
    Ioc (p.2 + r * ((e.iv : ℝ) / 12)) (p.2 + r * (((e.iv + 1 : Nat) : ℝ) / 12))
  else
    Ioc (p.1 + r * ((e.iu : ℝ) / 12)) (p.1 + r * (((e.iu + 1 : Nat) : ℝ) / 12)) ×ˢ
    Ico (p.2 - r * (((e.iv + 1 : Nat) : ℝ) / 12)) (p.2 - r * ((e.iv : ℝ) / 12))

noncomputable def probeR (p : ℝ × ℝ) (r : ℝ) (e : RectEntry) (sgn : Bool) : Set (ℝ × ℝ) :=
  if sgn then
    Ioo (p.1 - r * ((e.ax0 : ℝ) / 240)) (p.1 - r * ((e.ax1 : ℝ) / 240)) ×ˢ
    Ioo (p.2 + r * ((e.y0 : ℝ) / 240)) (p.2 + r * ((e.y1 : ℝ) / 240))
  else
    Ioo (p.1 - r * ((e.ax0 : ℝ) / 240)) (p.1 - r * ((e.ax1 : ℝ) / 240)) ×ˢ
    Ioo (p.2 - r * ((e.y1 : ℝ) / 240)) (p.2 - r * ((e.y0 : ℝ) / 240))

noncomputable def capA (p : ℝ × ℝ) (r : ℝ) (e : RectEntry) : Set (ℝ × ℝ) :=
  leftCapClosed p r (((e.iu + 1 : Nat) : ℝ) / 12)

lemma measurableSet_cellQ (p : ℝ × ℝ) (r : ℝ) (e : RectEntry) (sgn : Bool) :
    MeasurableSet (cellQ p r e sgn) := by
  unfold cellQ
  cases sgn <;> simp [measurableSet_Ioc.prod measurableSet_Ioc, measurableSet_Ioc.prod measurableSet_Ico]

lemma measurableSet_probeR (p : ℝ × ℝ) (r : ℝ) (e : RectEntry) (sgn : Bool) :
    MeasurableSet (probeR p r e sgn) := by
  unfold probeR
  cases sgn <;> simp [measurableSet_Ioo.prod measurableSet_Ioo]

lemma measurableSet_capA (p : ℝ × ℝ) (r : ℝ) (e : RectEntry) :
    MeasurableSet (capA p r e) :=
  measurableSet_leftCapClosed _ _ _

lemma leftHalfDisk_subset_capA {p : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) (e : RectEntry) :
    leftHalfDisk p r ⊆ capA p r e := by
  intro q hq
  refine ⟨?_, hq.2⟩
  have hnn : 0 ≤ r * (((e.iu + 1 : Nat) : ℝ) / 12) := by positivity
  linarith [hq.1]

lemma cellQ_props {p q : ℝ × ℝ} {r : ℝ} {e : RectEntry} {sgn : Bool}
    (hr : 0 < r) (he : rectCheckOne e = true) (hq : q ∈ cellQ p r e sgn) :
    p.1 < q.1 ∧ q.1 ≤ p.1 + r * (((e.iu + 1 : Nat) : ℝ) / 12) ∧
    (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ r ^ 2 ∧ dist2 p q ≤ r := by
  have hcirc : (((e.iu + 1 : Nat) : ℝ) / 12) ^ 2 + (((e.iv + 1 : Nat) : ℝ) / 12) ^ 2 ≤ 1 := by
    have hnat : ((e.iu + 1 : Nat) : ℝ) ^ 2 + ((e.iv + 1 : Nat) : ℝ) ^ 2 ≤ 144 := by
      exact_mod_cast (by simpa [sq] using (rectCheckOne_extract he).2.2.1 : (e.iu + 1) ^ 2 + (e.iv + 1) ^ 2 ≤ 144)
    linarith
  have hiu0 : (0 : ℝ) ≤ (e.iu : ℝ) / 12 := by positivity
  have hiv0 : (0 : ℝ) ≤ (e.iv : ℝ) / 12 := by positivity
  have hdx1 : 0 < q.1 - p.1 := by
    unfold cellQ at hq; cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at hq <;> nlinarith [hq.1.1]
  have hdx2 : q.1 - p.1 ≤ r * (((e.iu + 1 : Nat) : ℝ) / 12) := by
    unfold cellQ at hq; cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at hq <;> linarith [hq.1.2]
  have hdy : (q.2 - p.2) ^ 2 ≤ (r * (((e.iv + 1 : Nat) : ℝ) / 12)) ^ 2 := by
    have hriv : 0 ≤ r * ((e.iv : ℝ) / 12) := mul_nonneg (le_of_lt hr) hiv0
    unfold cellQ at hq
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at hq
      have h1 : 0 ≤ p.2 - q.2 := by linarith [hq.2.2]
      have h2 : p.2 - q.2 ≤ r * (((e.iv + 1 : Nat) : ℝ) / 12) := by linarith [hq.2.1]
      nlinarith
    · simp only [↓reduceIte, Set.mem_prod, Set.mem_Ioc] at hq
      have h1 : 0 ≤ q.2 - p.2 := by linarith [hq.2.1]
      have h2 : q.2 - p.2 ≤ r * (((e.iv + 1 : Nat) : ℝ) / 12) := by linarith [hq.2.2]
      nlinarith
  have hsq : (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 ≤ r ^ 2 := by
    have hdxsq : (q.1 - p.1) ^ 2 ≤ (r * (((e.iu + 1 : Nat) : ℝ) / 12)) ^ 2 := by nlinarith
    have hsum : (r * (((e.iu + 1 : Nat) : ℝ) / 12)) ^ 2 + (r * (((e.iv + 1 : Nat) : ℝ) / 12)) ^ 2 =
        r ^ 2 * ((((e.iu + 1 : Nat) : ℝ) / 12) ^ 2 + (((e.iv + 1 : Nat) : ℝ) / 12) ^ 2) := by ring
    nlinarith [sq_nonneg r]
  refine ⟨by linarith, by linarith, hsq, ?_⟩
  unfold dist2
  rw [Real.sqrt_le_left (le_of_lt hr)]
  have hsym : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by ring
  linarith

lemma probeR_props {p w : ℝ × ℝ} {r : ℝ} {e : RectEntry} {sgn : Bool}
    (hr : 0 < r) (he : rectCheckOne e = true) (hw : w ∈ probeR p r e sgn) :
    w.1 < p.1 ∧ r ^ 2 < (w.1 - p.1) ^ 2 + (w.2 - p.2) ^ 2 := by
  have hrad : (1 : ℝ) ≤ ((e.ax1 : ℝ) / 240) ^ 2 + ((e.y0 : ℝ) / 240) ^ 2 := by
    have hnat : (57600 : ℝ) ≤ (e.ax1 : ℝ) ^ 2 + (e.y0 : ℝ) ^ 2 := by
      exact_mod_cast (by simpa [sq] using (rectCheckOne_extract he).2.2.2.2.2.2.2.2.2.1 : 57600 ≤ e.ax1 ^ 2 + e.y0 ^ 2)
    linarith
  have hax1 : (0 : ℝ) ≤ (e.ax1 : ℝ) / 240 := by positivity
  have hy0 : (0 : ℝ) < (e.y0 : ℝ) / 240 := by
    have : (0 : ℝ) < (e.y0 : ℝ) := by exact_mod_cast (rectCheckOne_extract he).2.2.2.2.2.1
    positivity
  unfold probeR at hw
  have hrx : 0 ≤ r * ((e.ax1 : ℝ) / 240) := mul_nonneg (le_of_lt hr) hax1
  have hry : 0 ≤ r * ((e.y0 : ℝ) / 240) := mul_nonneg (le_of_lt hr) (le_of_lt hy0)
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioo] at hw
    have hdx : r * ((e.ax1 : ℝ) / 240) < p.1 - w.1 := by linarith [hw.1.2]
    have hdy : r * ((e.y0 : ℝ) / 240) < p.2 - w.2 := by linarith [hw.2.2]
    refine ⟨by linarith, ?_⟩
    have hdxsq : (r * ((e.ax1 : ℝ) / 240)) ^ 2 < (w.1 - p.1) ^ 2 := by nlinarith
    have hdysq : (r * ((e.y0 : ℝ) / 240)) ^ 2 < (w.2 - p.2) ^ 2 := by nlinarith
    have hsum : (r * ((e.ax1 : ℝ) / 240)) ^ 2 + (r * ((e.y0 : ℝ) / 240)) ^ 2 =
        r ^ 2 * (((e.ax1 : ℝ) / 240) ^ 2 + ((e.y0 : ℝ) / 240) ^ 2) := by ring
    nlinarith [sq_nonneg r]
  · simp only [↓reduceIte, Set.mem_prod, Set.mem_Ioo] at hw
    have hdx : r * ((e.ax1 : ℝ) / 240) < p.1 - w.1 := by linarith [hw.1.2]
    have hdy : r * ((e.y0 : ℝ) / 240) < w.2 - p.2 := by linarith [hw.2.1]
    refine ⟨by linarith, ?_⟩
    have hdxsq : (r * ((e.ax1 : ℝ) / 240)) ^ 2 < (w.1 - p.1) ^ 2 := by nlinarith
    have hdysq : (r * ((e.y0 : ℝ) / 240)) ^ 2 < (w.2 - p.2) ^ 2 := by nlinarith
    have hsum : (r * ((e.ax1 : ℝ) / 240)) ^ 2 + (r * ((e.y0 : ℝ) / 240)) ^ 2 =
        r ^ 2 * (((e.ax1 : ℝ) / 240) ^ 2 + ((e.y0 : ℝ) / 240) ^ 2) := by ring
    nlinarith [sq_nonneg r]

lemma disjoint_capA_probeR {p : ℝ × ℝ} {r : ℝ} {e : RectEntry} {sgn : Bool}
    (hr : 0 < r) (he : rectCheckOne e = true) :
    Disjoint (capA p r e) (probeR p r e sgn) := by
  rw [Set.disjoint_left]
  intro w hwc hwr
  have h1 := hwc.2
  have h2 := (probeR_props hr he hwr).2
  linarith

lemma dist2_cellQ_probeR_le {p q w : ℝ × ℝ} {r : ℝ} {e : RectEntry} {sgn : Bool}
    (hr : 0 < r) (he : rectCheckOne e = true)
    (hq : q ∈ cellQ p r e sgn) (hw : w ∈ probeR p r e sgn) :
    dist2 q w ≤ r := by
  have h20 : (((e.iv + 1 : Nat) : ℝ) / 12) ≤ (e.y0 : ℝ) / 240 := by
    have hnat : ((e.iv + 1 : Nat) : ℝ) * 20 ≤ (e.y0 : ℝ) := by exact_mod_cast (rectCheckOne_extract he).2.2.2.2.2.2.2.2.1
    linarith
  have hdiag : ((((e.iu + 1 : Nat) : ℝ) / 12) + (e.ax0 : ℝ) / 240) ^ 2 +
      ((e.y1 : ℝ) / 240 - (e.iv : ℝ) / 12) ^ 2 ≤ 1 := by
    have hx := rectCheckOne_extract he
    have hy1_ge : e.iv * 20 ≤ e.y1 := by omega
    have hnat : (((e.iu + 1 : Nat) * 20 + e.ax0 : Nat) : ℝ) ^ 2 +
        ((e.y1 - e.iv * 20 : Nat) : ℝ) ^ 2 ≤ 57600 := by
      exact_mod_cast (by simpa [sq] using hx.2.2.2.2.2.2.2.2.2.2.1 :
        ((e.iu + 1) * 20 + e.ax0) ^ 2 + (e.y1 - e.iv * 20) ^ 2 ≤ 57600)
    have hcast : ((e.y1 - e.iv * 20 : Nat) : ℝ) = (e.y1 : ℝ) - (e.iv : ℝ) * 20 := by
      rw [Nat.cast_sub hy1_ge]; push_cast; ring
    have hcast2 : (((e.iu + 1 : Nat) * 20 + e.ax0 : Nat) : ℝ) = ((e.iu + 1 : Nat) : ℝ) * 20 + (e.ax0 : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul]; norm_num
    rw [hcast, hcast2] at hnat
    clear hx hy1_ge hcast hcast2
    nlinarith
  unfold cellQ at hq; unfold probeR at hw
  have hdx0 : 0 ≤ q.1 - w.1 := by
    have hiu0 : 0 ≤ r * ((e.iu : ℝ) / 12) := by positivity
    have hax1 : 0 ≤ r * ((e.ax1 : ℝ) / 240) := by positivity
    cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo] at hq hw <;>
    linarith [hq.1.1, hw.1.2]
  have hdx1 : q.1 - w.1 ≤ r * ((((e.iu + 1 : Nat) : ℝ) / 12) + (e.ax0 : ℝ) / 240) := by
    cases sgn <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo] at hq hw <;>
    linarith [hq.1.2, hw.1.1]
  have hdy : (q.2 - w.2) ^ 2 ≤ (r * ((e.y1 : ℝ) / 240 - (e.iv : ℝ) / 12)) ^ 2 := by
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico, Set.mem_Ioo] at hq hw
      have h1 : 0 ≤ q.2 - w.2 := by nlinarith [hq.2.1, hw.2.2]
      have h2 : q.2 - w.2 ≤ r * ((e.y1 : ℝ) / 240 - (e.iv : ℝ) / 12) := by linarith [hq.2.2, hw.2.1]
      nlinarith
    · simp only [↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioo] at hq hw
      have h1 : 0 ≤ w.2 - q.2 := by nlinarith [hq.2.2, hw.2.1]
      have h2 : w.2 - q.2 ≤ r * ((e.y1 : ℝ) / 240 - (e.iv : ℝ) / 12) := by linarith [hq.2.1, hw.2.2]
      nlinarith
  unfold dist2
  rw [Real.sqrt_le_left (le_of_lt hr)]
  have hdxsq : (q.1 - w.1) ^ 2 ≤ (r * ((((e.iu + 1 : Nat) : ℝ) / 12) + (e.ax0 : ℝ) / 240)) ^ 2 := by
    nlinarith
  have hsum : (r * ((((e.iu + 1 : Nat) : ℝ) / 12) + (e.ax0 : ℝ) / 240)) ^ 2 +
      (r * ((e.y1 : ℝ) / 240 - (e.iv : ℝ) / 12)) ^ 2 =
      r ^ 2 * (((((e.iu + 1 : Nat) : ℝ) / 12) + (e.ax0 : ℝ) / 240) ^ 2 +
        ((e.y1 : ℝ) / 240 - (e.iv : ℝ) / 12) ^ 2) := by ring
  nlinarith [sq_nonneg r]

lemma unitSquareMeasure_cellQ {p : ℝ × ℝ} {r : ℝ} {e : RectEntry} {sgn : Bool}
    (hr : 0 < r) (he : rectCheckOne e = true) (hp : p ∈ interiorSquare r) :
    unitSquareMeasure (cellQ p r e sgn) = ENNReal.ofReal (r ^ 2 / 144) := by
  have hiu12 : (((e.iu + 1 : Nat) : ℝ) / 12) ≤ 1 := by
    have hlt := (rectCheckOne_extract he).1
    have : ((e.iu + 1 : Nat) : ℝ) ≤ 12 := by exact_mod_cast (by omega : e.iu + 1 ≤ 12)
    linarith
  have hiv12 : (((e.iv + 1 : Nat) : ℝ) / 12) ≤ 1 := by
    have hlt := (rectCheckOne_extract he).2.1
    have : ((e.iv + 1 : Nat) : ℝ) ≤ 12 := by exact_mod_cast (by omega : e.iv + 1 ≤ 12)
    linarith
  have hiu0 : (0 : ℝ) ≤ (e.iu : ℝ) / 12 := by positivity
  have hiv0 : (0 : ℝ) ≤ (e.iv : ℝ) / 12 := by positivity
  have hiul : (e.iu : ℝ) / 12 ≤ ((e.iu + 1 : Nat) : ℝ) / 12 := by push_cast; linarith
  have hivl : (e.iv : ℝ) / 12 ≤ ((e.iv + 1 : Nat) : ℝ) / 12 := by push_cast; linarith
  unfold cellQ
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [unitSquareMeasure_Ioc_prod_Ico (by nlinarith [hp.1.1]) (by nlinarith) (by nlinarith [hp.1.2])
      (by nlinarith [hp.2.1]) (by nlinarith) (by nlinarith [hp.2.2])]
    congr 1; push_cast; ring
  · simp only [↓reduceIte]
    rw [unitSquareMeasure_Ioc_prod_Ioc (by nlinarith [hp.1.1]) (by nlinarith) (by nlinarith [hp.1.2])
      (by nlinarith [hp.2.1]) (by nlinarith) (by nlinarith [hp.2.2])]
    congr 1; push_cast; ring

lemma unitSquareMeasure_probeR {p : ℝ × ℝ} {r : ℝ} {e : RectEntry} {sgn : Bool}
    (hr : 0 < r) (he : rectCheckOne e = true) (hp : p ∈ interiorSquare r) :
    unitSquareMeasure (probeR p r e sgn) = ENNReal.ofReal (r ^ 2 * rectBval e) := by
  have hx := rectCheckOne_extract he
  have hax0 : (e.ax0 : ℝ) / 240 ≤ 2 := by
    have : (e.ax0 : ℝ) ≤ 480 := by exact_mod_cast hx.2.2.2.2.1
    linarith
  have hy1 : (e.y1 : ℝ) / 240 ≤ 2 := by
    have : (e.y1 : ℝ) ≤ 480 := by exact_mod_cast hx.2.2.2.2.2.2.2.1
    linarith
  have hax10 : (e.ax1 : ℝ) ≤ (e.ax0 : ℝ) := by exact_mod_cast (le_of_lt hx.2.2.2.1)
  have hy01 : (e.y0 : ℝ) ≤ (e.y1 : ℝ) := by exact_mod_cast (le_of_lt hx.2.2.2.2.2.2.1)
  have hax1_nn : (0 : ℝ) ≤ (e.ax1 : ℝ) / 240 := by positivity
  have hy0_nn : (0 : ℝ) ≤ (e.y0 : ℝ) / 240 := by positivity
  have hsub1 : ((e.ax0 - e.ax1 : Nat) : ℝ) = (e.ax0 : ℝ) - (e.ax1 : ℝ) :=
    Nat.cast_sub (le_of_lt hx.2.2.2.1)
  have hsub2 : ((e.y1 - e.y0 : Nat) : ℝ) = (e.y1 : ℝ) - (e.y0 : ℝ) :=
    Nat.cast_sub (le_of_lt hx.2.2.2.2.2.2.1)
  clear hx
  unfold probeR rectBval
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [unitSquareMeasure_Ioo_prod_Ioo (by nlinarith [hp.1.1]) (by nlinarith) (by nlinarith [hp.1.2])
      (by nlinarith [hp.2.1]) (by nlinarith) (by nlinarith [hp.2.2])]
    rw [hsub1, hsub2]; congr 1; ring
  · simp only [↓reduceIte]
    rw [unitSquareMeasure_Ioo_prod_Ioo (by nlinarith [hp.1.1]) (by nlinarith) (by nlinarith [hp.1.2])
      (by nlinarith [hp.2.1]) (by nlinarith) (by nlinarith [hp.2.2])]
    rw [hsub1, hsub2]; congr 1; ring

lemma unitSquareMeasure_capA_le {p : ℝ × ℝ} {r : ℝ} {e : RectEntry}
    (hr : 0 < r) (he : rectCheckOne e = true) (hp : p ∈ interiorSquare r) :
    unitSquareMeasure (capA p r e) ≤ ENNReal.ofReal (r ^ 2 * rectAval e) := by
  have hx := rectCheckOne_extract he
  have hu1 : (((e.iu + 1 : Nat) : ℝ) / 12) ≤ 1 := by
    have : ((e.iu + 1 : Nat) : ℝ) ≤ 12 := by exact_mod_cast (by omega : e.iu + 1 ≤ 12)
    linarith
  refine (unitSquareMeasure_leftCapClosed_le hr (by positivity) hu1 hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (rectAval_ge_capFormula he) (sq_nonneg r)

lemma disjoint_cellQ {p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    {idx₁ idx₂ : Fin rectList68.length} {s₁ s₂ : Bool} (hne : (idx₁, s₁) ≠ (idx₂, s₂)) :
    Disjoint (cellQ p r (rectList68.get idx₁) s₁) (cellQ p r (rectList68.get idx₂) s₂) := by
  rw [Set.disjoint_left]
  intro q h1 h2
  by_cases hs : s₁ = s₂
  · subst hs
    have hidx : idx₁ ≠ idx₂ := fun h => hne (by simp [h])
    rcases rectList68_key_inj hidx with hiu | hiv
    · have h1x : p.1 + r * (((rectList68.get idx₁).iu : ℝ) / 12) < q.1 ∧
          q.1 ≤ p.1 + r * ((((rectList68.get idx₁).iu + 1 : Nat) : ℝ) / 12) := by
        unfold cellQ at h1; cases s₁ <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at h1 <;> exact h1.1
      have h2x : p.1 + r * (((rectList68.get idx₂).iu : ℝ) / 12) < q.1 ∧
          q.1 ≤ p.1 + r * ((((rectList68.get idx₂).iu + 1 : Nat) : ℝ) / 12) := by
        unfold cellQ at h2; cases s₁ <;> simp only [↓reduceIte, Bool.false_eq_true, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at h2 <;> exact h2.1
      rcases lt_or_gt_of_ne hiu with hlt | hlt
      · have hstep : (((rectList68.get idx₁).iu + 1 : Nat) : ℝ) ≤ ((rectList68.get idx₂).iu : ℝ) := by
          exact_mod_cast hlt
        nlinarith
      · have hstep : (((rectList68.get idx₂).iu + 1 : Nat) : ℝ) ≤ ((rectList68.get idx₁).iu : ℝ) := by
          exact_mod_cast hlt
        nlinarith
    · rcases lt_or_gt_of_ne hiv with hlt | hlt
      · have hstep : (((rectList68.get idx₁).iv + 1 : Nat) : ℝ) ≤ ((rectList68.get idx₂).iv : ℝ) := by
          exact_mod_cast hlt
        unfold cellQ at h1 h2
        cases s₁
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at h1 h2
          nlinarith [h1.2.1, h2.2.2]
        · simp only [↓reduceIte, Set.mem_prod, Set.mem_Ioc] at h1 h2
          nlinarith [h1.2.2, h2.2.1]
      · have hstep : (((rectList68.get idx₂).iv + 1 : Nat) : ℝ) ≤ ((rectList68.get idx₁).iv : ℝ) := by
          exact_mod_cast hlt
        unfold cellQ at h1 h2
        cases s₁
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at h1 h2
          nlinarith [h2.2.1, h1.2.2]
        · simp only [↓reduceIte, Set.mem_prod, Set.mem_Ioc] at h1 h2
          nlinarith [h2.2.2, h1.2.1]
  · unfold cellQ at h1 h2
    have hiv1 : (0 : ℝ) ≤ ((rectList68.get idx₁).iv : ℝ) / 12 := by positivity
    have hiv2 : (0 : ℝ) ≤ ((rectList68.get idx₂).iv : ℝ) / 12 := by positivity
    cases s₁ <;> cases s₂
    · exact hs rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at h1 h2
      nlinarith [h1.2.2, h2.2.1]
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_Ioc, Set.mem_Ico] at h1 h2
      nlinarith [h1.2.1, h2.2.2]
    · exact hs rfl


lemma measurableSet_isLeftmost_prod (n : ℕ) (i : Fin n) :
    MeasurableSet {z : (Fin n → ℝ × ℝ) × ℝ | isLeftmost z.1 z.2 i} := by
  have hdist : ∀ a b : Fin n, Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ => dist2 (z.1 a) (z.1 b)) := by
    intro a b
    have hc : Continuous (fun z : (Fin n → ℝ × ℝ) × ℝ => dist2 (z.1 a) (z.1 b)) := by
      unfold dist2
      have ha1 : Continuous (fun z : (Fin n → ℝ × ℝ) × ℝ => (z.1 a).1) :=
        continuous_fst.comp ((continuous_apply a).comp continuous_fst)
      have hb1 : Continuous (fun z : (Fin n → ℝ × ℝ) × ℝ => (z.1 b).1) :=
        continuous_fst.comp ((continuous_apply b).comp continuous_fst)
      have ha2 : Continuous (fun z : (Fin n → ℝ × ℝ) × ℝ => (z.1 a).2) :=
        continuous_snd.comp ((continuous_apply a).comp continuous_fst)
      have hb2 : Continuous (fun z : (Fin n → ℝ × ℝ) × ℝ => (z.1 b).2) :=
        continuous_snd.comp ((continuous_apply b).comp continuous_fst)
      exact (((ha1.sub hb1).pow 2).add ((ha2.sub hb2).pow 2)).sqrt
    exact hc.measurable
  have heq : {z : (Fin n → ℝ × ℝ) × ℝ | isLeftmost z.1 z.2 i} =
      ⋃ G : SimpleGraph (Fin n),
        {z | threshGraph z.1 z.2 = G} ∩ {z | isLeftmostIn z.1 G i} := by
    ext z
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro h; exact ⟨threshGraph z.1 z.2, rfl, h⟩
    · rintro ⟨G, rfl, h⟩; exact h
  rw [heq]
  refine MeasurableSet.iUnion fun G => MeasurableSet.inter ?_ ?_
  · have hG : {z : (Fin n → ℝ × ℝ) × ℝ | threshGraph z.1 z.2 = G} =
        ⋂ a : Fin n, ⋂ b : Fin n,
          if G.Adj a b then {z | a ≠ b ∧ dist2 (z.1 a) (z.1 b) ≤ z.2}
          else {z | ¬ (a ≠ b ∧ dist2 (z.1 a) (z.1 b) ≤ z.2)} := by
      ext z
      simp only [mem_iInter]
      constructor
      · intro h a b
        rw [← h]
        by_cases hadj : (threshGraph z.1 z.2).Adj a b
        · simp only [hadj, ↓reduceIte]; exact hadj
        · simp only [hadj, ↓reduceIte]; exact hadj
      · intro h
        ext a b
        have hab := h a b
        by_cases hga : G.Adj a b
        · simp only [hga, ↓reduceIte] at hab
          simp only [hga, iff_true]; exact hab
        · simp only [hga, ↓reduceIte] at hab
          simp only [hga, iff_false]; exact hab
    rw [hG]
    refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
    have hm : MeasurableSet {z : (Fin n → ℝ × ℝ) × ℝ | a ≠ b ∧ dist2 (z.1 a) (z.1 b) ≤ z.2} := by
      by_cases hab : a ≠ b
      · simpa [hab] using measurableSet_le (hdist a b) measurable_snd
      · simp [hab]
    split_ifs
    · exact hm
    · exact hm.compl
  · have hL : {z : (Fin n → ℝ × ℝ) × ℝ | isLeftmostIn z.1 G i} =
        ⋂ j : Fin n,
          if G.Reachable i j then
            {z | (z.1 i).1 < (z.1 j).1} ∪ ({z | (z.1 i).1 = (z.1 j).1} ∩ {z | i.1 ≤ j.1})
          else Set.univ := by
      ext z
      simp only [mem_iInter, isLeftmostIn, lexLE]
      constructor
      · intro h j
        by_cases hr : G.Reachable i j
        · simp only [hr, ↓reduceIte, Set.mem_union, Set.mem_inter_iff]; exact h j hr
        · simp [hr]
      · intro h j hr
        have hj := h j
        simp only [hr, ↓reduceIte, Set.mem_union, Set.mem_inter_iff] at hj
        exact hj
    rw [hL]
    refine MeasurableSet.iInter fun j => ?_
    split_ifs
    · have m1 : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ => (z.1 i).1) :=
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
      have m2 : Measurable (fun z : (Fin n → ℝ × ℝ) × ℝ => (z.1 j).1) :=
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
      exact (measurableSet_lt m1 m2).union
        ((measurableSet_eq_fun m1 m2).inter (MeasurableSet.const _))
    · exact MeasurableSet.univ


lemma prob_isLeftmost_le_of_interior (m : ℕ) (i : Fin (m + 2)) {r : ℝ}
    (hr0 : 0 < r) (hr4 : 4 * r ≤ 1) :
    ∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2) ≤
      8 * r + (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1) -
      (((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 *
        (rectList68.map fun e =>
          (1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m).sum := by
  let eEquiv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ × ℝ) i
  have hmp : MeasurePreserving eEquiv (configMeasure (m + 2))
      (unitSquareMeasure.prod (configMeasure (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => unitSquareMeasure) i
  have hmeas_X : MeasurableSet {X : Fin (m + 2) → ℝ × ℝ | isLeftmost X r i} := by
    have hcomp : Measurable (fun X : Fin (m + 2) → ℝ × ℝ => (X, r)) :=
      measurable_id.prodMk measurable_const
    exact hcomp (measurableSet_isLeftmost_prod (m + 2) i)
  let S : Set ((ℝ × ℝ) × (Fin (m + 1) → ℝ × ℝ)) :=
    {z | isLeftmost (eEquiv.symm z) r i}
  have hmeas_S : MeasurableSet S := eEquiv.symm.measurable hmeas_X
  have hint_eq : ∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2) =
      (configMeasure (m + 2)).real {X | isLeftmost X r i} := by
    have hfn : (fun X : Fin (m + 2) → ℝ × ℝ => if isLeftmost X r i then (1 : ℝ) else 0) =
        Set.indicator {X | isLeftmost X r i} (fun _ => (1 : ℝ)) := by
      funext X; simp [Set.indicator]
    rw [hfn, integral_indicator hmeas_X, setIntegral_const, smul_eq_mul, mul_one]
  rw [hint_eq]
  have hmeas_eq : configMeasure (m + 2) {X | isLeftmost X r i} =
      (unitSquareMeasure.prod (configMeasure (m + 1))) S := by
    have hpre : eEquiv ⁻¹' S = {X | isLeftmost X r i} := by
      ext X; simp [S]
    rw [← hpre, hmp.measure_preimage hmeas_S.nullMeasurableSet]
  rw [Measure.real, hmeas_eq, Measure.prod_apply hmeas_S]
  let gainSum : ℝ := (rectList68.map fun e =>
    (1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m).sum
  let C_int : ℝ := (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1) -
    (((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 * gainSum
  have hpi_le : (Real.pi / 2) * r ^ 2 ≤ 1 := by
    have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
    nlinarith [sq_nonneg r]
  have hslice_int : ∀ p ∈ interiorSquare r,
      configMeasure (m + 1) (Prod.mk p ⁻¹' S) ≤ ENNReal.ofReal C_int ∧ 0 ≤ C_int := by
    intro p hp
    let E0 : Set (Fin (m + 1) → ℝ × ℝ) := Set.pi Set.univ (fun _ => (leftHalfDisk p r)ᶜ)
    let G' : Fin (m + 1) × Fin rectList68.length × Bool → Set (Fin (m + 1) → ℝ × ℝ) :=
      fun ⟨j, idx, sgn⟩ =>
        let e := rectList68.get idx
        Set.pi Set.univ (fun k => if k = j then cellQ p r e sgn else (capA p r e)ᶜ) \
        Set.pi Set.univ (fun k => if k = j then cellQ p r e sgn else (capA p r e ∪ probeR p r e sgn)ᶜ)
    have hE0_meas : MeasurableSet E0 :=
      MeasurableSet.univ_pi fun _ => (measurableSet_leftHalfDisk p r).compl
    have hG'_meas : ∀ α, MeasurableSet (G' α) := by
      rintro ⟨j, idx, sgn⟩
      dsimp only [G']
      refine (MeasurableSet.univ_pi fun k => ?_).diff (MeasurableSet.univ_pi fun k => ?_)
      · split_ifs
        · exact measurableSet_cellQ _ _ _ _
        · exact (measurableSet_capA _ _ _).compl
      · split_ifs
        · exact measurableSet_cellQ _ _ _ _
        · exact ((measurableSet_capA _ _ _).union (measurableSet_probeR _ _ _ _)).compl
    have hG'_sub_E0 : ∀ α, G' α ⊆ E0 := by
      rintro ⟨j, idx, sgn⟩ Y hY k _
      have he : rectCheckOne (rectList68.get idx) = true :=
        List.all_eq_true.mp thm_rect68_all_ok _ (List.get_mem _ _)
      have hY1 := hY.1 k (Set.mem_univ k)
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte] at hY1
        intro hhd
        have hq := (cellQ_props hr0 he hY1).1
        linarith [hhd.1]
      · simp only [hkj, ↓reduceIte] at hY1
        exact fun hhd => hY1 (leftHalfDisk_subset_capA (le_of_lt hr0) _ hhd)
    have hG'_disj_S : ∀ α, Disjoint (Prod.mk p ⁻¹' S) (G' α) := by
      rintro ⟨j, idx, sgn⟩
      rw [Set.disjoint_left]
      intro Y hYS hYG
      have he : rectCheckOne (rectList68.get idx) = true :=
        List.all_eq_true.mp thm_rect68_all_ok _ (List.get_mem _ _)
      let X := eEquiv.symm (p, Y)
      have hXi : X i = p := by simp [X, eEquiv]
      have hXk : ∀ k : Fin (m + 1), X (i.succAbove k) = Y k := fun k => by simp [X, eEquiv]
      have hY1 := hYG.1
      have hY2 := hYG.2
      have hjQ : Y j ∈ cellQ p r (rectList68.get idx) sgn := by
        simpa using hY1 j (Set.mem_univ j)
      have hex_m : ∃ k : Fin (m + 1), k ≠ j ∧ Y k ∈ probeR p r (rectList68.get idx) sgn := by
        by_contra hall
        push Not at hall
        apply hY2
        intro k _
        by_cases hkj : k = j
        · subst hkj; simpa using hjQ
        · simp only [hkj, ↓reduceIte, mem_compl_iff, mem_union, not_or]
          have hncap : Y k ∉ capA p r (rectList68.get idx) := by
            have := hY1 k (Set.mem_univ k)
            simpa [hkj] using this
          exact ⟨hncap, hall k hkj⟩
      rcases hex_m with ⟨k, hkj, hkR⟩
      have hlm : isLeftmost X r i := hYS
      have hne_ij : i ≠ i.succAbove j := (Fin.succAbove_ne i j).symm
      have hne_jk : i.succAbove j ≠ i.succAbove k := fun heq => hkj (Fin.succAbove_right_injective heq).symm
      have hadj1 : (threshGraph X r).Adj i (i.succAbove j) := by
        refine ⟨hne_ij, ?_⟩
        rw [hXi, hXk j]
        exact (cellQ_props hr0 he hjQ).2.2.2
      have hadj2 : (threshGraph X r).Adj (i.succAbove j) (i.succAbove k) := by
        refine ⟨hne_jk, ?_⟩
        rw [hXk j, hXk k]
        exact dist2_cellQ_probeR_le hr0 he hjQ hkR
      have hreach : (threshGraph X r).Reachable i (i.succAbove k) :=
        hadj1.reachable.trans hadj2.reachable
      have hlex := hlm (i.succAbove k) hreach
      unfold lexLE at hlex; rw [hXi, hXk k] at hlex
      have hlt := (probeR_props hr0 he hkR).1
      rcases hlex with h1 | ⟨h1, _⟩ <;> linarith
    have hS_sub_E0 : Prod.mk p ⁻¹' S ⊆ E0 := by
      intro Y hYS k _ hhd
      let X := eEquiv.symm (p, Y)
      have hXi : X i = p := by simp [X, eEquiv]
      have hXk : X (i.succAbove k) = Y k := by simp [X, eEquiv]
      have hlm : isLeftmost X r i := hYS
      have hdist : dist2 (X i) (X (i.succAbove k)) ≤ r := by
        rw [hXi, hXk]; unfold dist2; rw [Real.sqrt_le_left (le_of_lt hr0)]
        have hsym : (p.1 - (Y k).1) ^ 2 + (p.2 - (Y k).2) ^ 2 =
            ((Y k).1 - p.1) ^ 2 + ((Y k).2 - p.2) ^ 2 := by ring
        linarith [hhd.2]
      have hadj : (threshGraph X r).Adj i (i.succAbove k) := ⟨(Fin.succAbove_ne i k).symm, hdist⟩
      have hlex := hlm (i.succAbove k) hadj.reachable
      unfold lexLE at hlex; rw [hXi, hXk] at hlex
      rcases hlex with h1 | ⟨h1, _⟩ <;> linarith [hhd.1]
    have hG'_pw : Pairwise (Function.onFun Disjoint G') := by
      rintro ⟨j₁, idx₁, s₁⟩ ⟨j₂, idx₂, s₂⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      intro Y h1 h2
      have he1 : rectCheckOne (rectList68.get idx₁) = true :=
        List.all_eq_true.mp thm_rect68_all_ok _ (List.get_mem _ _)
      have he2 : rectCheckOne (rectList68.get idx₂) = true :=
        List.all_eq_true.mp thm_rect68_all_ok _ (List.get_mem _ _)
      by_cases hj : j₁ = j₂
      · subst hj
        have his : (idx₁, s₁) ≠ (idx₂, s₂) := fun h => hne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
        have hq1 : Y j₁ ∈ cellQ p r (rectList68.get idx₁) s₁ := by simpa using h1.1 j₁ (Set.mem_univ j₁)
        have hq2 : Y j₁ ∈ cellQ p r (rectList68.get idx₂) s₂ := by simpa using h2.1 j₁ (Set.mem_univ j₁)
        exact Set.disjoint_left.mp (disjoint_cellQ hr0 his) hq1 hq2
      · have hq1 : Y j₁ ∈ cellQ p r (rectList68.get idx₁) s₁ := by simpa using h1.1 j₁ (Set.mem_univ j₁)
        have hq2 : Y j₂ ∈ cellQ p r (rectList68.get idx₂) s₂ := by simpa using h2.1 j₂ (Set.mem_univ j₂)
        have hnc1 : Y j₂ ∉ capA p r (rectList68.get idx₁) := by
          have := h1.1 j₂ (Set.mem_univ j₂); simpa [Ne.symm hj] using this
        have hnc2 : Y j₁ ∉ capA p r (rectList68.get idx₂) := by
          have := h2.1 j₁ (Set.mem_univ j₁); simpa [hj] using this
        have hp1 := cellQ_props hr0 he1 hq1
        have hp2 := cellQ_props hr0 he2 hq2
        have hgt1 : p.1 + r * ((((rectList68.get idx₁).iu + 1 : Nat) : ℝ) / 12) < (Y j₂).1 := by
          by_contra hle; push Not at hle
          exact hnc1 ⟨hle, hp2.2.2.1⟩
        have hgt2 : p.1 + r * ((((rectList68.get idx₂).iu + 1 : Nat) : ℝ) / 12) < (Y j₁).1 := by
          by_contra hle; push Not at hle
          exact hnc2 ⟨hle, hp1.2.2.1⟩
        linarith [hp1.2.1, hp2.2.1]
    let U : Set (Fin (m + 1) → ℝ × ℝ) := ⋃ α ∈ (Finset.univ : Finset _), G' α
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion _ fun α _ => hG'_meas α
    have hU_sub_E0 : U ⊆ E0 := Set.iUnion₂_subset fun α _ => hG'_sub_E0 α
    have hS_sub_diff : Prod.mk p ⁻¹' S ⊆ E0 \ U := by
      intro Y hYS
      refine ⟨hS_sub_E0 hYS, ?_⟩
      intro hYU
      rcases Set.mem_iUnion₂.mp hYU with ⟨α, _, hYα⟩
      exact Set.disjoint_left.mp (hG'_disj_S α) hYS hYα
    have hU_val : configMeasure (m + 1) U = ∑ α, configMeasure (m + 1) (G' α) := by
      rw [measure_biUnion_finset (fun α _ β _ h => hG'_pw h) (fun α _ => hG'_meas α)]
    have hE0_val : configMeasure (m + 1) E0 = ENNReal.ofReal ((1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) := by
      dsimp only [E0, configMeasure]
      rw [Measure.pi_pi]
      have hc : unitSquareMeasure (leftHalfDisk p r)ᶜ = ENNReal.ofReal (1 - (Real.pi / 2) * r ^ 2) := by
        rw [measure_compl (measurableSet_leftHalfDisk p r) (measure_ne_top _ _), measure_univ,
          unitSquareMeasure_leftHalfDisk hr0 hp, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
          ← ENNReal.ofReal_sub _ (by positivity)]
      simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [ENNReal.ofReal_pow (by linarith)]
    have hG'_lb : ∀ (j : Fin (m + 1)) (idx : Fin rectList68.length) (sgn : Bool),
        let e := rectList68.get idx
        ENNReal.ofReal ((r ^ 2 / 144) *
          ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)) ≤
          configMeasure (m + 1) (G' (j, idx, sgn)) := by
      intro j idx sgn
      dsimp only [G']
      set e := rectList68.get idx
      have he : rectCheckOne e = true := List.all_eq_true.mp thm_rect68_all_ok _ (List.get_mem _ _)
      let A1 := Set.pi Set.univ (fun k : Fin (m + 1) => if k = j then cellQ p r e sgn else (capA p r e)ᶜ)
      let A2 := Set.pi Set.univ (fun k : Fin (m + 1) => if k = j then cellQ p r e sgn else (capA p r e ∪ probeR p r e sgn)ᶜ)
      have hA2_sub : A2 ⊆ A1 := by
        intro Y hY k _
        have hk := hY k (Set.mem_univ k)
        by_cases hkj : k = j
        · simpa [hkj] using hk
        · simp only [hkj, ↓reduceIte, mem_compl_iff, mem_union, not_or] at hk ⊢
          exact hk.1
      have hA2_meas : MeasurableSet A2 := MeasurableSet.univ_pi fun k => by
        split_ifs
        · exact measurableSet_cellQ _ _ _ _
        · exact ((measurableSet_capA _ _ _).union (measurableSet_probeR _ _ _ _)).compl
      rw [measure_sdiff hA2_sub hA2_meas.nullMeasurableSet (measure_ne_top _ _)]
      have hA_le : r ^ 2 * rectAval e ≤ 1 / 2 := by
        have h4 := rectAval_le_four he; nlinarith [sq_nonneg r]
      have hB_le : r ^ 2 * rectBval e ≤ 1 / 2 := by
        have h4 := rectBval_le_four he; nlinarith [sq_nonneg r]
      have hcap_le_real : unitSquareMeasure.real (capA p r e) ≤ r ^ 2 * rectAval e := by
        rw [Measure.real]
        have hle := unitSquareMeasure_capA_le hr0 he hp
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [ENNReal.toReal_ofReal (by have := rectAval_pos he; positivity)] at h1
        exact h1
      have hcap_nn : 0 ≤ unitSquareMeasure.real (capA p r e) := ENNReal.toReal_nonneg
      have hcap_eq_ofReal : unitSquareMeasure (capA p r e) =
          ENNReal.ofReal (unitSquareMeasure.real (capA p r e)) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have hcomp1 : unitSquareMeasure (capA p r e)ᶜ =
          ENNReal.ofReal (1 - unitSquareMeasure.real (capA p r e)) := by
        rw [measure_compl (measurableSet_capA p r e) (measure_ne_top _ _), measure_univ,
          hcap_eq_ofReal, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
          ← ENNReal.ofReal_sub _ hcap_nn]
      have hcomp2 : unitSquareMeasure (capA p r e ∪ probeR p r e sgn)ᶜ =
          ENNReal.ofReal (1 - unitSquareMeasure.real (capA p r e) - r ^ 2 * rectBval e) := by
        rw [measure_compl ((measurableSet_capA p r e).union (measurableSet_probeR p r e sgn))
            (measure_ne_top _ _), measure_univ,
          measure_union (disjoint_capA_probeR hr0 he) (measurableSet_probeR p r e sgn),
          hcap_eq_ofReal, unitSquareMeasure_probeR hr0 he hp,
          ← ENNReal.ofReal_add hcap_nn (by have := rectBval_pos he; positivity),
          show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
          ← ENNReal.ofReal_sub _ (by have := rectBval_pos he; positivity)]
        congr 1; ring
      have hprod_ite : ∀ c : ℝ≥0∞,
          (∏ k : Fin (m + 1), if k = j then ENNReal.ofReal (r ^ 2 / 144) else c) =
            ENNReal.ofReal (r ^ 2 / 144) * c ^ m := by
        intro c
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [↓reduceIte]
        congr 1
        have heq : ∀ k ∈ Finset.univ.erase j, (if k = j then ENNReal.ofReal (r ^ 2 / 144) else c) = c := by
          intro k hk; simp [(Finset.mem_erase.mp hk).1]
        rw [Finset.prod_congr rfl heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin]
        simp
      have hA1_val : configMeasure (m + 1) A1 =
          ENNReal.ofReal ((r ^ 2 / 144) * (1 - unitSquareMeasure.real (capA p r e)) ^ m) := by
        dsimp only [A1, configMeasure]
        rw [Measure.pi_pi]
        have hstep : (∏ k : Fin (m + 1), unitSquareMeasure (if k = j then cellQ p r e sgn else (capA p r e)ᶜ)) =
            ∏ k : Fin (m + 1), if k = j then ENNReal.ofReal (r ^ 2 / 144) else
              ENNReal.ofReal (1 - unitSquareMeasure.real (capA p r e)) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          split_ifs
          · exact unitSquareMeasure_cellQ hr0 he hp
          · exact hcomp1
        rw [hstep, hprod_ite, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      have hA2_val : configMeasure (m + 1) A2 =
          ENNReal.ofReal ((r ^ 2 / 144) * (1 - unitSquareMeasure.real (capA p r e) - r ^ 2 * rectBval e) ^ m) := by
        dsimp only [A2, configMeasure]
        rw [Measure.pi_pi]
        have hstep : (∏ k : Fin (m + 1), unitSquareMeasure (if k = j then cellQ p r e sgn else (capA p r e ∪ probeR p r e sgn)ᶜ)) =
            ∏ k : Fin (m + 1), if k = j then ENNReal.ofReal (r ^ 2 / 144) else
              ENNReal.ofReal (1 - unitSquareMeasure.real (capA p r e) - r ^ 2 * rectBval e) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          split_ifs
          · exact unitSquareMeasure_cellQ hr0 he hp
          · exact hcomp2
        rw [hstep, hprod_ite, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      rw [hA1_val, hA2_val, ← ENNReal.ofReal_sub _ (mul_nonneg (by positivity) (pow_nonneg (by linarith) m))]
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hmono := pow_sub_pow_mono (m := m)
        (b := r ^ 2 * rectBval e)
        (x := 1 - r ^ 2 * rectAval e)
        (y := 1 - unitSquareMeasure.real (capA p r e))
        (by have := rectBval_pos he; positivity) (by linarith) (by linarith)
      simpa [sub_sub, mul_add] using hmono
    have hU_lb : ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 * gainSum) ≤
        configMeasure (m + 1) U := by
      rw [hU_val]
      have hterm_nn : ∀ e ∈ rectList68,
          0 ≤ (1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m := by
        intro e he_mem
        have he := List.all_eq_true.mp thm_rect68_all_ok e he_mem
        have h4a := rectAval_le_four he
        have h4b := rectBval_le_four he
        have hb0 := rectBval_pos he
        refine sub_nonneg.mpr (pow_le_pow_left₀ (by nlinarith [sq_nonneg r]) (by nlinarith [sq_nonneg r]) m)
      have hsum_ge :
          ∑ α : Fin (m + 1) × Fin rectList68.length × Bool,
            ENNReal.ofReal ((r ^ 2 / 144) *
              ((1 - r ^ 2 * rectAval (rectList68.get α.2.1)) ^ m -
               (1 - r ^ 2 * (rectAval (rectList68.get α.2.1) + rectBval (rectList68.get α.2.1))) ^ m)) ≤
          ∑ α : Fin (m + 1) × Fin rectList68.length × Bool, configMeasure (m + 1) (G' α) := by
        refine Finset.sum_le_sum fun ⟨j, idx, sgn⟩ _ => hG'_lb j idx sgn
      refine le_trans ?_ hsum_ge
      rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => mul_nonneg (by positivity)
        (hterm_nn _ (List.get_mem _ _)))]
      apply ENNReal.ofReal_le_ofReal
      have hprod_sum :
          (∑ α : Fin (m + 1) × Fin rectList68.length × Bool,
            (r ^ 2 / 144) *
              ((1 - r ^ 2 * rectAval (rectList68.get α.2.1)) ^ m -
               (1 - r ^ 2 * (rectAval (rectList68.get α.2.1) + rectBval (rectList68.get α.2.1))) ^ m)) =
          (((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 * gainSum := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, ← two_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hlist : (∑ idx : Fin rectList68.length,
            2 * ((r ^ 2 / 144) *
              ((1 - r ^ 2 * rectAval (rectList68.get idx)) ^ m -
               (1 - r ^ 2 * (rectAval (rectList68.get idx) + rectBval (rectList68.get idx))) ^ m))) =
            (2 * (r ^ 2 / 144)) * gainSum := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
          refine congrArg ((2 * (r ^ 2 / 144)) * ·) ?_
          dsimp only [gainSum]
          rw [← List.sum_ofFn]
          exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
        rw [hlist]
        ring
      rw [hprod_sum]
    refine ⟨?_, ?_⟩
    · calc configMeasure (m + 1) (Prod.mk p ⁻¹' S)
          ≤ configMeasure (m + 1) (E0 \ U) := measure_mono hS_sub_diff
        _ = configMeasure (m + 1) E0 - configMeasure (m + 1) U :=
            measure_sdiff hU_sub_E0 hU_meas.nullMeasurableSet (measure_ne_top _ _)
        _ ≤ ENNReal.ofReal ((1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) -
              ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 * gainSum) := by
            rw [hE0_val]
            exact tsub_le_tsub_left hU_lb _
        _ = ENNReal.ofReal C_int := by
            rw [← ENNReal.ofReal_sub]
            have hgs_nn : 0 ≤ gainSum := by
              dsimp only [gainSum]
              refine List.sum_nonneg ?_
              intro x hx
              rcases List.mem_map.mp hx with ⟨e, he_mem, rfl⟩
              have he := List.all_eq_true.mp thm_rect68_all_ok e he_mem
              have h4a := rectAval_le_four he; have h4b := rectBval_le_four he; have hb0 := rectBval_pos he
              exact sub_nonneg.mpr (pow_le_pow_left₀ (by nlinarith [sq_nonneg r]) (by nlinarith [sq_nonneg r]) m)
            positivity
    · have hU_le_E0 : ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 * gainSum) ≤
          ENNReal.ofReal ((1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) := by
        rw [← hE0_val]
        exact hU_lb.trans (measure_mono hU_sub_E0)
      have hle_real := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) (m + 1))).mp hU_le_E0
      dsimp only [C_int]
      linarith
  have hpt_le : ∀ p : ℝ × ℝ,
      configMeasure (m + 1) (Prod.mk p ⁻¹' S) ≤
        (interiorSquare r).indicator (fun _ => ENNReal.ofReal C_int) p +
        (interiorSquare r)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p := by
    intro p
    by_cases hp : p ∈ interiorSquare r
    · simp only [indicator_of_mem hp, indicator_of_notMem (Set.notMem_compl_iff.mpr hp), add_zero]
      exact (hslice_int p hp).1
    · simp only [indicator_of_notMem hp, indicator_of_mem (show p ∈ (interiorSquare r)ᶜ from hp), zero_add]
      exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  have hlint : ∫⁻ p, configMeasure (m + 1) (Prod.mk p ⁻¹' S) ∂unitSquareMeasure ≤
      ENNReal.ofReal C_int + ENNReal.ofReal (8 * r) := by
    calc ∫⁻ p, configMeasure (m + 1) (Prod.mk p ⁻¹' S) ∂unitSquareMeasure
        ≤ ∫⁻ p, ((interiorSquare r).indicator (fun _ => ENNReal.ofReal C_int) p +
            (interiorSquare r)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p) ∂unitSquareMeasure :=
          lintegral_mono hpt_le
      _ = (∫⁻ p, (interiorSquare r).indicator (fun _ => ENNReal.ofReal C_int) p ∂unitSquareMeasure) +
            ∫⁻ p, (interiorSquare r)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) p ∂unitSquareMeasure :=
          lintegral_add_left (measurable_const.indicator (measurableSet_interiorSquare r)) _
      _ = ENNReal.ofReal C_int * unitSquareMeasure (interiorSquare r) +
            unitSquareMeasure (interiorSquare r)ᶜ := by
          rw [lintegral_indicator_const (measurableSet_interiorSquare r),
            lintegral_indicator_const (measurableSet_interiorSquare r).compl, one_mul]
      _ ≤ ENNReal.ofReal C_int * 1 + ENNReal.ofReal (8 * r) := by
          refine add_le_add ?_ (unitSquareMeasure_compl_interiorSquare_le (le_of_lt hr0) hr4)
          exact mul_le_mul_right ((measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])) _
      _ = ENNReal.ofReal C_int + ENNReal.ofReal (8 * r) := by rw [mul_one]
  have hC_nn : 0 ≤ C_int :=
    (hslice_int ((1 / 2 : ℝ), (1 / 2 : ℝ))
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩).2
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hlint
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hC_nn, ENNReal.toReal_ofReal (by positivity)] at htoReal
  dsimp only [C_int, gainSum] at htoReal
  linarith


private lemma integral_grid_tail_le {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 ≤ Real.sqrt 2) :
    ∫ r in r0..Real.sqrt 2, (Real.sqrt 2 / r + 1) ^ 2 ≤ 4 / r0 + 4 := by
  have hcont1 : ContinuousOn (fun r : ℝ => (Real.sqrt 2 / r + 1) ^ 2) (uIcc r0 (Real.sqrt 2)) := by
    rw [uIcc_of_le hr1]
    refine ContinuousOn.pow (ContinuousOn.add ?_ continuousOn_const) 2
    exact continuousOn_const.div continuousOn_id (fun r hr => ne_of_gt (lt_of_lt_of_le hr0 hr.1))
  have hcont2 : ContinuousOn (fun r : ℝ => 4 / r ^ 2 + 2) (uIcc r0 (Real.sqrt 2)) := by
    rw [uIcc_of_le hr1]
    refine ContinuousOn.add (continuousOn_const.div (continuousOn_pow 2)
      (fun r hr => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hr0 hr.1)))) continuousOn_const
  have hmono : ∫ r in r0..Real.sqrt 2, (Real.sqrt 2 / r + 1) ^ 2 ≤
      ∫ r in r0..Real.sqrt 2, (4 / r ^ 2 + 2) := by
    refine intervalIntegral.integral_mono_on hr1 hcont1.intervalIntegrable hcont2.intervalIntegrable ?_
    intro r hr
    have hsq : (Real.sqrt 2 / r) ^ 2 = 2 / r ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have h1 : (Real.sqrt 2 / r + 1) ^ 2 ≤ 2 * (Real.sqrt 2 / r) ^ 2 + 2 := by
      nlinarith [sq_nonneg (Real.sqrt 2 / r - 1)]
    rw [hsq] at h1
    have h2 : 2 * (2 / r ^ 2) = 4 / r ^ 2 := by ring
    linarith
  have hftc : ∫ r in r0..Real.sqrt 2, (4 / r ^ 2 + 2) =
      (-4 / Real.sqrt 2 + 2 * Real.sqrt 2) - (-4 / r0 + 2 * r0) := by
    have hderiv : ∀ r ∈ uIcc r0 (Real.sqrt 2),
        HasDerivAt (fun x : ℝ => -4 / x + 2 * x) (4 / r ^ 2 + 2) r := by
      intro r hr
      rw [uIcc_of_le hr1] at hr
      have hrne : r ≠ 0 := ne_of_gt (lt_of_lt_of_le hr0 hr.1)
      have h1 : HasDerivAt (fun x : ℝ => -4 / x) (4 / r ^ 2) r := by
        have hfn : (fun x : ℝ => -4 / x) = fun x => -4 * x⁻¹ := by funext x; ring
        rw [hfn]
        convert (hasDerivAt_inv hrne).const_mul (-4 : ℝ) using 1
        ring
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by
        simpa using (hasDerivAt_id r).const_mul 2
      exact h1.add h2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable
  rw [hftc] at hmono
  have hsq2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hdiv2 : 0 ≤ 4 / Real.sqrt 2 := by positivity
  have h1 : -4 / Real.sqrt 2 = -(4 / Real.sqrt 2) := by ring
  have h2 : -4 / r0 = -(4 / r0) := by ring
  linarith [hmono, hsq2, hdiv2, hr0, h1, h2]

private lemma gain_one_Ioc_ge {m : ℕ} (hm : 254 ≤ m) {r0 s : ℝ}
    (hs_pos : 0 < s) (hr0_pos : 0 < r0) (hr0_eighth : r0 ≤ 1 / 8)
    (hs_pow8 : s ^ 8 = ((m + 2 : ℕ) : ℝ)) (hr0_eq : r0 = 1 / s ^ 3)
    {e : RectEntry} (he_mem : e ∈ rectList68) :
    let A := rectAval e
    let B := rectBval e
    let bm := (m : ℝ) * A
    let bmb := (m : ℝ) * (A + B)
    Real.exp (-A ^ 2 / s ^ 4) *
      (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
        Real.exp (-(bm / 2) * r0 ^ 2) *
          (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
    Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb) ≤
      ∫ r in Ioc (0 : ℝ) r0, r ^ 2 *
        ((1 - r ^ 2 * A) ^ m - (1 - r ^ 2 * (A + B)) ^ m) := by
  have he := List.all_eq_true.mp thm_rect68_all_ok e he_mem
  have hApos := rectAval_pos he
  have hBpos := rectBval_pos he
  have hA4 := rectAval_le_four he
  have hB4 := rectBval_le_four he
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set A := rectAval e
  set B := rectBval e
  set bm := (m : ℝ) * A
  set bmb := (m : ℝ) * (A + B)
  have hbm : 0 < bm := mul_pos hm_pos hApos
  have hbmb : 0 < bmb := mul_pos hm_pos (add_pos hApos hBpos)
  have hint1 : IntegrableOn (fun r : ℝ => r ^ 2 * (1 - r ^ 2 * A) ^ m) (Ioc 0 r0) :=
    ((continuous_pow 2).mul ((continuous_const.sub ((continuous_pow 2).mul continuous_const)).pow m)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun r : ℝ => r ^ 2 * (1 - r ^ 2 * (A + B)) ^ m) (Ioc 0 r0) :=
    ((continuous_pow 2).mul ((continuous_const.sub ((continuous_pow 2).mul continuous_const)).pow m)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hsub_eq : (∫ r in Ioc (0 : ℝ) r0, r ^ 2 * ((1 - r ^ 2 * A) ^ m - (1 - r ^ 2 * (A + B)) ^ m)) =
      (∫ r in Ioc (0 : ℝ) r0, r ^ 2 * (1 - r ^ 2 * A) ^ m) -
      ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * (1 - r ^ 2 * (A + B)) ^ m := by
    simp_rw [mul_sub]; exact integral_sub hint1 hint2
  dsimp only
  rw [hsub_eq]
  have h1_ge : Real.exp (-A ^ 2 / s ^ 4) *
      (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
        Real.exp (-(bm / 2) * r0 ^ 2) *
          (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) ≤
      ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * (1 - r ^ 2 * A) ^ m := by
    have hint_lb : IntegrableOn (fun r : ℝ => Real.exp (-A ^ 2 / s ^ 4) *
        (r ^ 2 * Real.exp (-bm * r ^ 2))) (Ioc 0 r0) :=
      ((integrableOn_sq_mul_exp_neg_mul_sq hbm).mono_set Ioc_subset_Ioi_self).const_mul _
    have hpt : ∀ r ∈ Ioc (0 : ℝ) r0,
        Real.exp (-A ^ 2 / s ^ 4) * (r ^ 2 * Real.exp (-bm * r ^ 2)) ≤
          r ^ 2 * (1 - r ^ 2 * A) ^ m := by
      intro r hr
      have hr_nn : 0 ≤ r := le_of_lt hr.1
      have hr2 : r ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [hr.1, hr.2, hr0_eighth]
      have hle_half : r ^ 2 * A ≤ 1 / 2 := by nlinarith [hr2, hA4, sq_nonneg r]
      have h1 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _))
        (exp_neg_add_sq_le_one_sub (mul_nonneg (sq_nonneg r) (le_of_lt hApos)) hle_half) m
      rw [← Real.exp_nat_mul] at h1
      have hmul_r4 : (m : ℝ) * r ^ 4 ≤ 1 / s ^ 4 := by
        have hr4 : r ^ 4 ≤ r0 ^ 4 := pow_le_pow_left₀ hr_nn hr.2 4
        have hmlt : (m : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
        have hbound : ((m + 2 : ℕ) : ℝ) * r0 ^ 4 = 1 / s ^ 4 := by
          rw [hr0_eq, ← hs_pow8]
          field_simp [ne_of_gt hs_pos]
        have hstepA : (m : ℝ) * r ^ 4 ≤ (m : ℝ) * r0 ^ 4 :=
          mul_le_mul_of_nonneg_left hr4 (le_of_lt hm_pos)
        have hstepB : (m : ℝ) * r0 ^ 4 ≤ ((m + 2 : ℕ) : ℝ) * r0 ^ 4 :=
          mul_le_mul_of_nonneg_right hmlt (pow_nonneg (le_of_lt hr0_pos) 4)
        linarith
      have hexp_le : Real.exp (-A ^ 2 / s ^ 4) * Real.exp (-bm * r ^ 2) ≤
          Real.exp ((m : ℝ) * (-(r ^ 2 * A) - (r ^ 2 * A) ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1' : -A ^ 2 / s ^ 4 = -(A ^ 2 * (1 / s ^ 4)) := by ring
        have h2' : (m : ℝ) * (-(r ^ 2 * A) - (r ^ 2 * A) ^ 2) =
            -bm * r ^ 2 - A ^ 2 * ((m : ℝ) * r ^ 4) := by dsimp only [bm]; ring
        have hmulA : A ^ 2 * ((m : ℝ) * r ^ 4) ≤ A ^ 2 * (1 / s ^ 4) :=
          mul_le_mul_of_nonneg_left hmul_r4 (sq_nonneg A)
        rw [h1', h2']
        linarith
      calc Real.exp (-A ^ 2 / s ^ 4) * (r ^ 2 * Real.exp (-bm * r ^ 2))
          = r ^ 2 * (Real.exp (-A ^ 2 / s ^ 4) * Real.exp (-bm * r ^ 2)) := by ring
        _ ≤ r ^ 2 * Real.exp ((m : ℝ) * (-(r ^ 2 * A) - (r ^ 2 * A) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (sq_nonneg r)
        _ ≤ r ^ 2 * (1 - r ^ 2 * A) ^ m := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    calc Real.exp (-A ^ 2 / s ^ 4) *
          (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
            Real.exp (-(bm / 2) * r0 ^ 2) *
              (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2))))
        ≤ Real.exp (-A ^ 2 / s ^ 4) *
            ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * Real.exp (-bm * r ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_sq_mul_exp_neg_mul_sq_Ioc_ge hbm (le_of_lt hr0_pos))
            (le_of_lt (Real.exp_pos _))
      _ = ∫ r in Ioc (0 : ℝ) r0, Real.exp (-A ^ 2 / s ^ 4) *
            (r ^ 2 * Real.exp (-bm * r ^ 2)) := (integral_const_mul _ _).symm
      _ ≤ ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * (1 - r ^ 2 * A) ^ m :=
          setIntegral_mono_on hint_lb hint1 measurableSet_Ioc hpt
  have h2_le : ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * (1 - r ^ 2 * (A + B)) ^ m ≤
      Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb) := by
    have hint_ub := integrableOn_sq_mul_exp_neg_mul_sq hbmb
    calc ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * (1 - r ^ 2 * (A + B)) ^ m
        ≤ ∫ r in Ioc (0 : ℝ) r0, r ^ 2 * Real.exp (-bmb * r ^ 2) := by
          refine setIntegral_mono_on hint2 (hint_ub.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
          intro r hr
          have hr2 : r ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [hr.1, hr.2, hr0_eighth]
          have hAB8 : A + B ≤ 8 := by linarith
          have hle1 : r ^ 2 * (A + B) ≤ 1 := by nlinarith [hr2, hAB8, sq_nonneg r]
          have h1 := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (r ^ 2 * (A + B))) m
          rw [← Real.exp_nat_mul] at h1
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
          convert h1 using 2; dsimp only [bmb]; ring
      _ ≤ ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-bmb * r ^ 2) :=
          setIntegral_mono_set hint_ub
            (Filter.Eventually.of_forall fun r => by positivity)
            (Filter.Eventually.of_forall fun _ hr => Ioc_subset_Ioi_self hr)
      _ = Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb) :=
          integral_sq_mul_exp_neg_mul_sq_Ioi hbmb
  linarith [h1_ge, h2_le]

theorem smtConst2D_le_one_step_probe :
    smtConst2D ≤ 1 / Real.sqrt 2 -
      (Real.sqrt Real.pi / 288) *
        (rectList68.map fun e =>
          1 / (rectAval e * Real.sqrt (rectAval e)) -
          1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum := by
  let s_of (n : ℕ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))
  let r0_of (n : ℕ) : ℝ := 1 / (s_of n) ^ 3
  let mainTerm (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ)))
  let rectTerm (n : ℕ) (e : RectEntry) : ℝ :=
    let m : ℝ := ((n - 2 : ℕ) : ℝ)
    let fac : ℝ := (Real.sqrt (n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (m * Real.sqrt m)
    let A := rectAval e
    let B := rectBval e
    (Real.sqrt Real.pi / 288) * fac *
      (Real.exp (-A ^ 2 / (s_of n) ^ 4) *
        (1 / (A * Real.sqrt A) -
          Real.exp (-(m * A / 2) * (r0_of n) ^ 2) * (1 / ((A / 2) * Real.sqrt (A / 2)))) -
       1 / ((A + B) * Real.sqrt (A + B)))
  let U (n : ℕ) : ℝ :=
    (4 / s_of n + 4 / (s_of n) ^ 4) + 4 / (s_of n) ^ 2 + mainTerm n -
      (rectList68.map (rectTerm n)).sum
  have hs_tend : Tendsto s_of atTop atTop := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
      have h1 : max b 0 ≤ Real.sqrt x := by
        rw [Real.le_sqrt (le_max_right b 0) (le_trans (sq_nonneg _) hx)]
        exact hx
      exact le_trans (le_max_left b 0) h1
    exact hsqrt.comp (hsqrt.comp (hsqrt.comp hnat))
  have hs_pow8 : ∀ n : ℕ, (s_of n) ^ 8 = (n : ℝ) := by
    intro n
    dsimp only [s_of]
    have h1 : Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 8
        = ((Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2) ^ 2 := by ring
      _ = (n : ℝ) := by rw [h1, h2, h3]
  have hs_pow4 : ∀ n : ℕ, (s_of n) ^ 4 = Real.sqrt (n : ℝ) := by
    intro n
    dsimp only [s_of]
    have h1 : Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (Real.sqrt (n : ℝ)) ^ 2 = Real.sqrt (n : ℝ) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 4
        = (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) ^ 2 := by ring
      _ = Real.sqrt (n : ℝ) := by rw [h1, h2]
  have hmain_tend : Tendsto mainTerm atTop (𝓝 (1 / Real.sqrt 2)) := by
    have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) atTop (𝓝 (1 / 2)) := by
      have heq : (fun n : ℕ => (n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ))) =ᶠ[atTop]
          fun n : ℕ => (1 / 2) * (1 - 1 / (n : ℝ))⁻¹ := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hne1 : (n : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [hsub]
        field_simp [hn0, hne1]
      rw [tendsto_congr' heq]
      have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h1sub : Tendsto (fun n : ℕ => (1 - 1 / (n : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
        (tendsto_const_nhds.sub hinv).inv₀ (by norm_num)
      simpa using h1sub.const_mul (1 / 2 : ℝ)
    have hsq := (Real.continuous_sqrt.tendsto (1 / 2)).comp hratio
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at hsq
    exact hsq.congr fun _ => rfl
  have hfac_tend : Tendsto (fun n : ℕ =>
      (Real.sqrt (n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (((n - 2 : ℕ) : ℝ) * Real.sqrt ((n - 2 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have heq : (fun n : ℕ =>
        (Real.sqrt (n : ℝ) * ((n - 1 : ℕ) : ℝ)) / (((n - 2 : ℕ) : ℝ) * Real.sqrt ((n - 2 : ℕ) : ℝ))) =ᶠ[atTop]
        fun n : ℕ => Real.sqrt ((1 - 2 / (n : ℝ))⁻¹) * ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))⁻¹) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hm_eq : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      have hm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hm_pos : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [hm_eq, hm1_eq]
      have hsq : Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 2) = Real.sqrt ((1 - 2 / (n : ℝ))⁻¹) := by
        rw [← Real.sqrt_div (le_of_lt hn0)]
        congr 1; field_simp [ne_of_gt hn0, ne_of_gt hm_pos]
      calc (Real.sqrt (n : ℝ) * ((n : ℝ) - 1)) / (((n : ℝ) - 2) * Real.sqrt ((n : ℝ) - 2))
          = (Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 2)) * (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
              field_simp [ne_of_gt hn0, ne_of_gt hm_pos, ne_of_gt (Real.sqrt_pos.mpr hm_pos)]
        _ = Real.sqrt ((1 - 2 / (n : ℝ))⁻¹) * ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ))⁻¹) := by
            rw [hsq]; congr 1; field_simp [ne_of_gt hn0, ne_of_gt hm_pos]
    rw [tendsto_congr' heq]
    have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h1.const_mul (2 : ℝ)
    have hinv2 : Tendsto (fun n : ℕ => (1 - 2 / (n : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
      (tendsto_const_nhds.sub h2).inv₀ (by norm_num)
    have hsq := (Real.continuous_sqrt.tendsto 1).comp (by simpa using hinv2)
    have hmul := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul (by simpa using hinv2)
    simpa using hsq.mul hmul
  have hrect_tend : ∀ e ∈ rectList68,
      Tendsto (fun n : ℕ => rectTerm n e) atTop
        (𝓝 ((Real.sqrt Real.pi / 288) *
          (1 / (rectAval e * Real.sqrt (rectAval e)) -
           1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))))) := by
    intro e he_mem
    have he := List.all_eq_true.mp thm_rect68_all_ok e he_mem
    have hApos := rectAval_pos he
    have hexp1 : Tendsto (fun n : ℕ => Real.exp (-(rectAval e) ^ 2 / (s_of n) ^ 4)) atTop (𝓝 1) := by
      have hp4 : Tendsto (fun n : ℕ => (s_of n) ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hs_tend
      have harg : Tendsto (fun n : ℕ => -(rectAval e) ^ 2 / (s_of n) ^ 4) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hp4).const_mul (-(rectAval e) ^ 2)
      have h0 := (Real.continuous_exp.tendsto 0).comp harg
      rw [Real.exp_zero] at h0
      exact h0.congr fun _ => rfl
    have hexp2 : Tendsto (fun n : ℕ => Real.exp (-(((n - 2 : ℕ) : ℝ) * rectAval e / 2) * (r0_of n) ^ 2))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ => (((n - 2 : ℕ) : ℝ) * rectAval e / 2) * (r0_of n) ^ 2) atTop atTop := by
        refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ => (rectAval e / 4) * (s_of n) ^ 2) ?_ ?_
        · filter_upwards [eventually_ge_atTop 4] with n hn
          have hm : ((n - 2 : ℕ) : ℝ) ≥ (n : ℝ) / 2 := by
            rw [Nat.cast_sub (by omega)]
            have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hs_pos : 0 < s_of n := by
            have : (0 : ℝ) < (n : ℝ) := by positivity
            exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr this))
          have hmul : (n : ℝ) * (r0_of n) ^ 2 = (s_of n) ^ 2 := by
            dsimp only [r0_of]
            rw [← hs_pow8 n]
            field_simp [ne_of_gt hs_pos]
          have hnn : 0 ≤ (r0_of n) ^ 2 := sq_nonneg _
          have h1 : (n : ℝ) / 2 * rectAval e / 2 * (r0_of n) ^ 2 = rectAval e / 4 * (s_of n) ^ 2 := by
            rw [← hmul]; ring
          have h2 : 0 ≤ rectAval e / 2 * (r0_of n) ^ 2 := by positivity
          nlinarith
        · exact Tendsto.const_mul_atTop (by positivity)
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_tend)
      have hneg := tendsto_neg_atTop_atBot.comp harg
      exact (Real.tendsto_exp_atBot.comp hneg).congr fun n => by
        simp only [Function.comp_apply]; congr 1; ring
    have hinner : Tendsto (fun n : ℕ =>
        Real.exp (-(rectAval e) ^ 2 / (s_of n) ^ 4) *
          (1 / (rectAval e * Real.sqrt (rectAval e)) -
            Real.exp (-(((n - 2 : ℕ) : ℝ) * rectAval e / 2) * (r0_of n) ^ 2) *
              (1 / ((rectAval e / 2) * Real.sqrt (rectAval e / 2)))) -
        1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))) atTop
        (𝓝 (1 / (rectAval e * Real.sqrt (rectAval e)) -
            1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e)))) := by
      have hsub1 := (tendsto_const_nhds (x := 1 / (rectAval e * Real.sqrt (rectAval e)))).sub
        (hexp2.mul (tendsto_const_nhds (x := 1 / ((rectAval e / 2) * Real.sqrt (rectAval e / 2)))))
      have hmul1 := hexp1.mul hsub1
      simpa using hmul1.sub
        (tendsto_const_nhds (x := 1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))))
    have hfull := (hfac_tend.const_mul (Real.sqrt Real.pi / 288)).mul hinner
    simpa [rectTerm] using hfull
  have hsum_tend : Tendsto (fun n : ℕ => (rectList68.map (rectTerm n)).sum) atTop
      (𝓝 ((Real.sqrt Real.pi / 288) *
        (rectList68.map fun e =>
          1 / (rectAval e * Real.sqrt (rectAval e)) -
          1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum)) := by
    have hgen : ∀ L : List RectEntry, (∀ e ∈ L, e ∈ rectList68) →
        Tendsto (fun n : ℕ => (L.map (rectTerm n)).sum) atTop
          (𝓝 ((Real.sqrt Real.pi / 288) *
            (L.map fun e =>
              1 / (rectAval e * Real.sqrt (rectAval e)) -
              1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum)) := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        exact (hrect_tend a (hL a (List.mem_cons_self ..))).add
          (ih fun e he => hL e (List.mem_cons_of_mem _ he))
    exact hgen rectList68 fun _ h => h
  have hU_tend : Tendsto U atTop
      (𝓝 (1 / Real.sqrt 2 -
        (Real.sqrt Real.pi / 288) *
          (rectList68.map fun e =>
            1 / (rectAval e * Real.sqrt (rectAval e)) -
            1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum)) := by
    have h1 : Tendsto (fun n : ℕ => 4 / s_of n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs_tend).const_mul (4 : ℝ)
    have h2 : Tendsto (fun n : ℕ => 4 / (s_of n) ^ 4) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hs_tend)).const_mul (4 : ℝ)
    have h3 : Tendsto (fun n : ℕ => 4 / (s_of n) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs_tend)).const_mul (4 : ℝ)
    have hall := ((h1.add h2).add h3).add hmain_tend |>.sub hsum_tend
    simpa [U] using hall
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (∫ X, mstLength n X ∂configMeasure n) / Real.sqrt (n : ℝ) ≤ U n := by
    filter_upwards [eventually_ge_atTop 256] with n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hs_ge2 : (2 : ℝ) ≤ s_of (m + 2) := by
      have hpow : (2 : ℝ) ^ 8 ≤ (s_of (m + 2)) ^ 8 := by
        rw [hs_pow8 (m + 2)]
        have h256 : (256 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hn
        have h28 : (2 : ℝ) ^ 8 = 256 := by norm_num
        linarith
      by_contra hlt; push Not at hlt
      have hs0 : 0 ≤ s_of (m + 2) := Real.sqrt_nonneg _
      have hlt8 : (s_of (m + 2)) ^ 8 < (2 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hs0 (by norm_num)
      linarith
    have hs_pos : 0 < s_of (m + 2) := by linarith
    have hr0_pos : 0 < r0_of (m + 2) := by dsimp only [r0_of]; positivity
    have hr0_le_eighth : r0_of (m + 2) ≤ 1 / 8 := by
      dsimp only [r0_of]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (8 : ℝ) ≤ (s_of (m + 2)) ^ 3 := by calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (s_of (m + 2)) ^ 3 := pow_le_pow_left₀ (by norm_num) hs_ge2 3
      linarith
    have hr0_le_sqrt2 : r0_of (m + 2) ≤ Real.sqrt 2 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hsqn_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    set r0 := r0_of (m + 2)
    let F_small (X : Fin (m + 2) → ℝ × ℝ) : ℝ :=
      ∑ i : Fin (m + 2), ∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0
    have hpt_mst : ∀ᵐ X ∂configMeasure (m + 2),
        mstLength (m + 2) X ≤ F_small X + (4 / r0 + 4) := by
      filter_upwards [configMeasure_mem_ae (m + 2)] with X hX
      have hkr := mstLength_le_sum_leftmost (Nat.succ_pos _) X hX
      have hsplit : ∀ i : Fin (m + 2),
          (∫ r in (0 : ℝ)..Real.sqrt 2, if isLeftmost X r i then (1 : ℝ) else 0) =
          (∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0) +
          (∫ r in r0..Real.sqrt 2, if isLeftmost X r i then (1 : ℝ) else 0) := by
        intro i
        have hanti : Antitone (fun r : ℝ => if isLeftmost X r i then (1 : ℝ) else 0) := by
          intro a b hab
          by_cases hb : isLeftmost X b i
          · simp [hb, isLeftmost_anti X hab hb]
          · by_cases ha : isLeftmost X a i <;> simp [ha, hb]
        have hi1 := hanti.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := r0)
        have hi2 := hanti.intervalIntegrable (μ := volume) (a := r0) (b := Real.sqrt 2)
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_of_le (le_of_lt hr0_pos)]
      have htail_sum : (∑ i : Fin (m + 2), ∫ r in r0..Real.sqrt 2, if isLeftmost X r i then (1 : ℝ) else 0) ≤
          4 / r0 + 4 := by
        have hint_i : ∀ i : Fin (m + 2),
            IntervalIntegrable (fun r : ℝ => if isLeftmost X r i then (1 : ℝ) else 0) volume r0 (Real.sqrt 2) := by
          intro i
          have hanti : Antitone (fun r : ℝ => if isLeftmost X r i then (1 : ℝ) else 0) := by
            intro a b hab
            by_cases hb : isLeftmost X b i
            · simp [hb, isLeftmost_anti X hab hb]
            · by_cases ha : isLeftmost X a i <;> simp [ha, hb]
          exact hanti.intervalIntegrable
        have hsum_int : ∀ s : Finset (Fin (m + 2)),
            IntervalIntegrable (fun r : ℝ => ∑ i ∈ s, if isLeftmost X r i then (1 : ℝ) else 0) volume r0 (Real.sqrt 2) ∧
            (∑ i ∈ s, ∫ r in r0..Real.sqrt 2, if isLeftmost X r i then (1 : ℝ) else 0) =
              ∫ r in r0..Real.sqrt 2, ∑ i ∈ s, if isLeftmost X r i then (1 : ℝ) else 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
              simp only [Finset.sum_empty]
              exact ⟨intervalIntegrable_const (μ := volume), by simp⟩
          | insert a t ha ih =>
            have hfun : (fun r : ℝ => ∑ i ∈ insert a t, if isLeftmost X r i then (1 : ℝ) else 0) =
                fun r => (if isLeftmost X r a then (1 : ℝ) else 0) +
                  (∑ i ∈ t, if isLeftmost X r i then (1 : ℝ) else 0) := by
              funext r; exact Finset.sum_insert ha
            rw [hfun]
            refine ⟨(hint_i a).add ih.1, ?_⟩
            rw [Finset.sum_insert ha, ih.2, intervalIntegral.integral_add (hint_i a) ih.1]
        rw [(hsum_int Finset.univ).2]
        have hgrid_int : IntervalIntegrable (fun r : ℝ => (Real.sqrt 2 / r + 1) ^ 2) volume r0 (Real.sqrt 2) := by
          have hc : ContinuousOn (fun r : ℝ => (Real.sqrt 2 / r + 1) ^ 2) (uIcc r0 (Real.sqrt 2)) := by
            rw [uIcc_of_le hr0_le_sqrt2]
            refine ContinuousOn.pow (ContinuousOn.add ?_ continuousOn_const) 2
            exact continuousOn_const.div continuousOn_id (fun r hr => ne_of_gt (lt_of_lt_of_le hr0_pos hr.1))
          exact hc.intervalIntegrable
        have hle_grid : ∫ r in r0..Real.sqrt 2, (∑ i : Fin (m + 2), if isLeftmost X r i then (1 : ℝ) else 0) ≤
            ∫ r in r0..Real.sqrt 2, (Real.sqrt 2 / r + 1) ^ 2 := by
          refine intervalIntegral.integral_mono_on hr0_le_sqrt2
            (hsum_int Finset.univ).1 hgrid_int ?_
          intro r hr
          have hsum_card : (∑ i : Fin (m + 2), if isLeftmost X r i then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun i : Fin (m + 2) => isLeftmost X r i).card : ℝ) := by
            rw [Finset.sum_boole]
          rw [hsum_card]
          exact card_isLeftmost_le_grid X hX (lt_of_lt_of_le hr0_pos hr.1)
        exact le_trans hle_grid (integral_grid_tail_le hr0_pos hr0_le_sqrt2)
      calc mstLength (m + 2) X
          ≤ ∑ i : Fin (m + 2), ∫ r in (0 : ℝ)..Real.sqrt 2, if isLeftmost X r i then (1 : ℝ) else 0 := hkr
        _ = F_small X + ∑ i : Fin (m + 2), ∫ r in r0..Real.sqrt 2, if isLeftmost X r i then (1 : ℝ) else 0 := by
            simp_rw [hsplit]; rw [Finset.sum_add_distrib]
        _ ≤ F_small X + (4 / r0 + 4) := by linarith
    have hfub_i : ∀ i : Fin (m + 2),
        Integrable (fun X => ∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0)
          (configMeasure (m + 2)) ∧
        (∫ X, (∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2)) =
          ∫ r in Ioc (0 : ℝ) r0, (∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2)) := by
      intro i
      let μr : Measure ℝ := volume.restrict (Ioc (0 : ℝ) r0)
      have : IsFiniteMeasure μr := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      let g : (Fin (m + 2) → ℝ × ℝ) × ℝ → ℝ := fun z => if isLeftmost z.1 z.2 i then 1 else 0
      have hg_meas : Measurable g :=
        measurable_const.ite (measurableSet_isLeftmost_prod (m + 2) i) measurable_const
      have hg_int : Integrable g ((configMeasure (m + 2)).prod μr) := by
        refine Integrable.mono' (integrable_const (1 : ℝ)) hg_meas.aestronglyMeasurable ?_
        filter_upwards with z
        dsimp only [g]
        split_ifs <;> norm_num
      refine ⟨hg_int.integral_prod_left, ?_⟩
      have h1 := integral_prod g hg_int
      have h2 := integral_prod_symm g hg_int
      exact h1.symm.trans h2
    have hF_int_gen : ∀ s : Finset (Fin (m + 2)),
        Integrable (fun X => ∑ i ∈ s, ∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0)
          (configMeasure (m + 2)) ∧
        (∫ X, (∑ i ∈ s, ∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2)) =
          ∑ i ∈ s, ∫ X, (∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        have hfun : (fun X : Fin (m + 2) → ℝ × ℝ =>
            ∑ i ∈ insert a t, ∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0) =
            fun X => (∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r a then (1 : ℝ) else 0) +
              (∑ i ∈ t, ∫ r in Ioc (0 : ℝ) r0, if isLeftmost X r i then (1 : ℝ) else 0) := by
          funext X; exact Finset.sum_insert ha
        rw [hfun]
        refine ⟨(hfub_i a).1.add ih.1, ?_⟩
        rw [integral_add (hfub_i a).1 ih.1, ih.2, Finset.sum_insert ha]
    have hF_int : Integrable F_small (configMeasure (m + 2)) := (hF_int_gen Finset.univ).1
    have hE_le : ∫ X, mstLength (m + 2) X ∂configMeasure (m + 2) ≤
        (∫ X, F_small X ∂configMeasure (m + 2)) + (4 / r0 + 4) := by
      have h1 := integral_mono_ae (mstLength_integrable (m + 2) (Nat.succ_pos _))
        (hF_int.add (integrable_const (4 / r0 + 4))) hpt_mst
      have hadd := integral_add hF_int (integrable_const (4 / r0 + 4))
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hadd
      exact h1.trans_eq hadd
    have hi_le : ∀ i : Fin (m + 2),
        (∫ r in Ioc (0 : ℝ) r0, ∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2)) ≤
          4 * r0 ^ 2 +
          Real.sqrt (Real.pi / (((m + 1 : ℕ) : ℝ) * (Real.pi / 2))) / 2 -
          (((m + 1 : ℕ) : ℝ) / 72) *
            (rectList68.map fun e =>
              let A := rectAval e
              let B := rectBval e
              let bm := (m : ℝ) * A
              let bmb := (m : ℝ) * (A + B)
              Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
                (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
                  Real.exp (-(bm / 2) * r0 ^ 2) *
                    (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
              Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb)).sum := by
      intro i
      let rhs (r : ℝ) : ℝ :=
        8 * r + (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1) -
        (((m + 1 : ℕ) : ℝ) / 72) * r ^ 2 *
          (rectList68.map fun e =>
            (1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m).sum
      have hcont_rhs : Continuous rhs := by
        dsimp only [rhs]
        refine ((continuous_const.mul continuous_id).add
          ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow (m + 1))).sub ?_
        refine (continuous_const.mul (continuous_pow 2)).mul ?_
        have hlist_cont : ∀ L : List RectEntry,
            Continuous (fun r : ℝ => (L.map fun e =>
              (1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m).sum) := by
          intro L
          induction L with
          | nil => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (((continuous_const.sub ((continuous_pow 2).mul continuous_const)).pow m).sub
              ((continuous_const.sub ((continuous_pow 2).mul continuous_const)).pow m)).add ih
        exact hlist_cont rectList68
      have hrhs_int : IntegrableOn rhs (Ioc (0 : ℝ) r0) :=
        hcont_rhs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hlhs_int : IntegrableOn
          (fun r => ∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2))
          (Ioc (0 : ℝ) r0) := by
        have hmeas_g : Measurable (fun z : (Fin (m + 2) → ℝ × ℝ) × ℝ => if isLeftmost z.1 z.2 i then (1 : ℝ) else 0) :=
          measurable_const.ite (measurableSet_isLeftmost_prod (m + 2) i) measurable_const
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) r0)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have hg_int : Integrable (fun z : (Fin (m + 2) → ℝ × ℝ) × ℝ => if isLeftmost z.1 z.2 i then (1 : ℝ) else 0)
            ((configMeasure (m + 2)).prod (volume.restrict (Ioc (0 : ℝ) r0))) := by
          refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas_g.aestronglyMeasurable ?_
          filter_upwards with z; split_ifs <;> norm_num
        exact hg_int.integral_prod_right
      have hstep1 : (∫ r in Ioc (0 : ℝ) r0, ∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2)) ≤
          ∫ r in Ioc (0 : ℝ) r0, rhs r := by
        refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun r hr => ?_
        exact prob_isLeftmost_le_of_interior m i hr.1 (by linarith [hr.2])
      have h_bdy : ∫ r in Ioc (0 : ℝ) r0, (8 * r) = 4 * r0 ^ 2 := by
        rw [← intervalIntegral.integral_of_le (le_of_lt hr0_pos)]
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) r0, HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * x) x := by
          intro x _
          convert (hasDerivAt_pow 2 x).const_mul (4 : ℝ) using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.mul continuous_id).intervalIntegrable 0 r0)]
        ring
      have h_main : ∫ r in Ioc (0 : ℝ) r0, (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1) ≤
          Real.sqrt (Real.pi / (((m + 1 : ℕ) : ℝ) * (Real.pi / 2))) / 2 := by
        have hb : 0 < ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) := by positivity
        have hint_lhs : IntegrableOn (fun r : ℝ => (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) (Ioc 0 r0) :=
          ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow (m + 1)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have hint_exp : IntegrableOn (fun r : ℝ => Real.exp (-(((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * r ^ 2)) (Ioi 0) :=
          (integrable_exp_neg_mul_sq hb).integrableOn
        calc ∫ r in Ioc (0 : ℝ) r0, (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)
            ≤ ∫ r in Ioc (0 : ℝ) r0, Real.exp (-(((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * r ^ 2) := by
              refine setIntegral_mono_on hint_lhs (hint_exp.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
              intro r hr
              have hpi_le : (Real.pi / 2) * r ^ 2 ≤ 1 := by
                have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_d6]
                have hr_le : r ≤ 1 / 8 := le_trans hr.2 hr0_le_eighth
                have hr2 : r ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
                  rw [sq, sq]; exact mul_le_mul hr_le hr_le (le_of_lt hr.1) (by norm_num)
                calc (Real.pi / 2) * r ^ 2 ≤ 2 * (1 / 8 : ℝ) ^ 2 :=
                      mul_le_mul hpi hr2 (sq_nonneg r) (by norm_num)
                  _ ≤ 1 := by norm_num
              have h1 := pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg ((Real.pi / 2) * r ^ 2)) (m + 1)
              rw [← Real.exp_nat_mul] at h1
              convert h1 using 2; ring
          _ ≤ ∫ r in Ioi (0 : ℝ), Real.exp (-(((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) * r ^ 2) :=
              setIntegral_mono_set hint_exp
                (Filter.Eventually.of_forall fun r => le_of_lt (Real.exp_pos _))
                (Filter.Eventually.of_forall fun _ hr => Ioc_subset_Ioi_self hr)
          _ = Real.sqrt (Real.pi / (((m + 1 : ℕ) : ℝ) * (Real.pi / 2))) / 2 :=
              integral_gaussian_Ioi _
      have h_gain_one : ∀ e ∈ rectList68,
          let A := rectAval e
          let B := rectBval e
          let bm := (m : ℝ) * A
          let bmb := (m : ℝ) * (A + B)
          Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
            (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
              Real.exp (-(bm / 2) * r0 ^ 2) *
                (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
          Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb) ≤
            ∫ r in Ioc (0 : ℝ) r0, r ^ 2 *
              ((1 - r ^ 2 * A) ^ m - (1 - r ^ 2 * (A + B)) ^ m) := fun _ he_mem =>
        gain_one_Ioc_ge (by omega) hs_pos hr0_pos hr0_le_eighth (hs_pow8 (m + 2)) rfl he_mem
      have hint_bdy : IntegrableOn (fun r : ℝ => 8 * r) (Ioc 0 r0) :=
        (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hint_main : IntegrableOn (fun r : ℝ => (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) (Ioc 0 r0) :=
        ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).pow (m + 1)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hint_list_sum : ∀ L : List RectEntry,
          IntegrableOn (fun r : ℝ => (L.map fun e => r ^ 2 *
            ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum)
            (Ioc 0 r0) ∧
          (∫ r in Ioc (0 : ℝ) r0, (L.map fun e => r ^ 2 *
            ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum) =
            (L.map fun e => ∫ r in Ioc (0 : ℝ) r0, r ^ 2 *
              ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a t ih =>
          have ha_int : IntegrableOn (fun r : ℝ => r ^ 2 *
              ((1 - r ^ 2 * rectAval a) ^ m - (1 - r ^ 2 * (rectAval a + rectBval a)) ^ m)) (Ioc 0 r0) :=
            ((continuous_pow 2).mul
              (((continuous_const.sub ((continuous_pow 2).mul continuous_const)).pow m).sub
               ((continuous_const.sub ((continuous_pow 2).mul continuous_const)).pow m))).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self
          simp only [List.map_cons, List.sum_cons]
          exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
      have hfactor : ∀ L : List RectEntry, ∀ r : ℝ,
          r ^ 2 * (L.map fun e => (1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m).sum =
          (L.map fun e => r ^ 2 * ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum := by
        intro L r
        induction L with
        | nil => simp
        | cons a t ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
      have hgain_sum_ge :
          (rectList68.map fun e =>
            let A := rectAval e; let B := rectBval e; let bm := (m : ℝ) * A; let bmb := (m : ℝ) * (A + B)
            Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
              (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
                Real.exp (-(bm / 2) * r0 ^ 2) *
                  (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
            Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb)).sum ≤
          (rectList68.map fun e => ∫ r in Ioc (0 : ℝ) r0, r ^ 2 *
            ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum := by
        have hgen : ∀ L : List RectEntry, (∀ e ∈ L, e ∈ rectList68) →
            (L.map fun e =>
              let A := rectAval e; let B := rectBval e; let bm := (m : ℝ) * A; let bmb := (m : ℝ) * (A + B)
              Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
                (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
                  Real.exp (-(bm / 2) * r0 ^ 2) *
                    (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
              Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb)).sum ≤
            (L.map fun e => ∫ r in Ioc (0 : ℝ) r0, r ^ 2 *
              ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (h_gain_one a (hL a (List.mem_cons_self ..)))
              (ih fun e he => hL e (List.mem_cons_of_mem _ he))
        exact hgen rectList68 fun _ h => h
      have hrhs_eval : ∫ r in Ioc (0 : ℝ) r0, rhs r =
          (∫ r in Ioc (0 : ℝ) r0, 8 * r) +
          (∫ r in Ioc (0 : ℝ) r0, (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) -
          (((m + 1 : ℕ) : ℝ) / 72) *
            (rectList68.map fun e => ∫ r in Ioc (0 : ℝ) r0, r ^ 2 *
              ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum := by
        have hint_bm : IntegrableOn (fun r : ℝ => 8 * r + (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) (Ioc 0 r0) :=
          hint_bdy.add hint_main
        have hint_sub : IntegrableOn (fun r : ℝ => (((m + 1 : ℕ) : ℝ) / 72) *
            (rectList68.map fun e => r ^ 2 *
              ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum) (Ioc 0 r0) :=
          (hint_list_sum rectList68).1.const_mul _
        have hfn : rhs = fun r => (8 * r + (1 - (Real.pi / 2) * r ^ 2) ^ (m + 1)) -
            (((m + 1 : ℕ) : ℝ) / 72) *
              (rectList68.map fun e => r ^ 2 *
                ((1 - r ^ 2 * rectAval e) ^ m - (1 - r ^ 2 * (rectAval e + rectBval e)) ^ m)).sum := by
          funext r; dsimp only [rhs]; rw [mul_assoc, hfactor rectList68 r]
        rw [hfn, integral_sub hint_bm hint_sub, integral_add hint_bdy hint_main]
        congr 1
        rw [integral_const_mul, (hint_list_sum rectList68).2]
      rw [hrhs_eval, h_bdy] at hstep1
      have hmul_gain := mul_le_mul_of_nonneg_left hgain_sum_ge (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 72)
      linarith
    have hF_eval : ∫ X, F_small X ∂configMeasure (m + 2) =
        ∑ i : Fin (m + 2), ∫ r in Ioc (0 : ℝ) r0,
          ∫ X, (if isLeftmost X r i then (1 : ℝ) else 0) ∂configMeasure (m + 2) := by
      dsimp only [F_small]
      rw [(hF_int_gen Finset.univ).2]
      exact Finset.sum_congr rfl fun i _ => (hfub_i i).2
    have hsum_i := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m + 2)))) fun i _ => hi_le i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_i
    rw [← hF_eval] at hsum_i
    have htotal : (∫ X, mstLength (m + 2) X ∂configMeasure (m + 2)) / Real.sqrt ((m + 2 : ℕ) : ℝ) ≤
        (4 / r0 + 4) / Real.sqrt ((m + 2 : ℕ) : ℝ) +
        Real.sqrt ((m + 2 : ℕ) : ℝ) * (4 * r0 ^ 2) +
        Real.sqrt ((m + 2 : ℕ) : ℝ) * (Real.sqrt (Real.pi / (((m + 1 : ℕ) : ℝ) * (Real.pi / 2))) / 2) -
        Real.sqrt ((m + 2 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) / 72) *
          (rectList68.map fun e =>
            let A := rectAval e; let B := rectBval e; let bm := (m : ℝ) * A; let bmb := (m : ℝ) * (A + B)
            Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
              (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
                Real.exp (-(bm / 2) * r0 ^ 2) *
                  (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
            Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb)).sum) := by
      have hdiv := div_le_div_of_nonneg_right (le_trans hE_le (add_le_add_left hsum_i _)) (le_of_lt hsqn_pos)
      have hnsq : ((m + 2 : ℕ) : ℝ) / Real.sqrt ((m + 2 : ℕ) : ℝ) = Real.sqrt ((m + 2 : ℕ) : ℝ) := by
        rw [div_eq_iff (ne_of_gt hsqn_pos), Real.mul_self_sqrt (by positivity)]
      calc (∫ X, mstLength (m + 2) X ∂configMeasure (m + 2)) / Real.sqrt ((m + 2 : ℕ) : ℝ)
          ≤ (((m + 2 : ℕ) : ℝ) * _ + (4 / r0 + 4)) / Real.sqrt ((m + 2 : ℕ) : ℝ) := hdiv
        _ = _ := by rw [add_div, mul_div_right_comm, hnsq]; ring
    have h_alg1 : (4 / r0 + 4) / Real.sqrt ((m + 2 : ℕ) : ℝ) =
        4 / s_of (m + 2) + 4 / (s_of (m + 2)) ^ 4 := by
      rw [← hs_pow4 (m + 2)]; dsimp only [r0, r0_of]
      field_simp [ne_of_gt hs_pos]
    have h_alg2 : Real.sqrt ((m + 2 : ℕ) : ℝ) * (4 * r0 ^ 2) = 4 / (s_of (m + 2)) ^ 2 := by
      rw [← hs_pow4 (m + 2)]; dsimp only [r0, r0_of]
      field_simp [ne_of_gt hs_pos]
    have h_alg3 : Real.sqrt ((m + 2 : ℕ) : ℝ) *
        (Real.sqrt (Real.pi / (((m + 1 : ℕ) : ℝ) * (Real.pi / 2))) / 2) = mainTerm (m + 2) := by
      dsimp only [mainTerm]
      have hsub1 : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
      rw [hsub1]
      have hpi_cancel : Real.pi / (((m + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 2 / ((m + 1 : ℕ) : ℝ) := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpi0, hm1]
      rw [hpi_cancel]
      have h2 : Real.sqrt (2 / ((m + 1 : ℕ) : ℝ)) / 2 = Real.sqrt (1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
        rw [show (2 : ℝ) / ((m + 1 : ℕ) : ℝ) = 4 * (1 / (2 * ((m + 1 : ℕ) : ℝ))) by ring,
          Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring
      rw [h2, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    have h_alg4 : Real.sqrt ((m + 2 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) / 72) *
        (rectList68.map fun e =>
          let A := rectAval e; let B := rectBval e; let bm := (m : ℝ) * A; let bmb := (m : ℝ) * (A + B)
          Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
            (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
              Real.exp (-(bm / 2) * r0 ^ 2) *
                (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
          Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb)).sum) =
        (rectList68.map (rectTerm (m + 2))).sum := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 254 ≤ m := by omega
        exact_mod_cast (by omega : 0 < m)
      have hgen : ∀ L : List RectEntry, (∀ e ∈ L, e ∈ rectList68) →
          Real.sqrt ((m + 2 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) / 72) *
            (L.map fun e =>
              let A := rectAval e; let B := rectBval e; let bm := (m : ℝ) * A; let bmb := (m : ℝ) * (A + B)
              Real.exp (-A ^ 2 / (s_of (m + 2)) ^ 4) *
                (Real.sqrt Real.pi / (4 * bm * Real.sqrt bm) -
                  Real.exp (-(bm / 2) * r0 ^ 2) *
                    (Real.sqrt Real.pi / (4 * (bm / 2) * Real.sqrt (bm / 2)))) -
              Real.sqrt Real.pi / (4 * bmb * Real.sqrt bmb)).sum) =
          (L.map (rectTerm (m + 2))).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons e t ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, mul_add]
          congr 1
          · have he := List.all_eq_true.mp thm_rect68_all_ok e (hL e (List.mem_cons_self ..))
            have hApos := rectAval_pos he
            have hBpos := rectBval_pos he
            dsimp only [rectTerm]
            have hsub2 : ((m + 2 - 2 : ℕ) : ℝ) = (m : ℝ) := by simp
            have hsub1 : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
            rw [hsub2, hsub1]
            have hs1 : Real.sqrt ((m : ℝ) * rectAval e) = Real.sqrt (m : ℝ) * Real.sqrt (rectAval e) :=
              Real.sqrt_mul hm_nn _
            have hs2 : Real.sqrt ((m : ℝ) * rectAval e / 2) = Real.sqrt (m : ℝ) * Real.sqrt (rectAval e / 2) := by
              rw [mul_div_assoc, Real.sqrt_mul hm_nn]
            have hs3 : Real.sqrt ((m : ℝ) * (rectAval e + rectBval e)) =
                Real.sqrt (m : ℝ) * Real.sqrt (rectAval e + rectBval e) :=
              Real.sqrt_mul hm_nn _
            rw [hs1, hs2, hs3]
            have hne_m : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            have hne_sm : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
            have hne_A : rectAval e ≠ 0 := ne_of_gt hApos
            have hne_sA : Real.sqrt (rectAval e) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hApos)
            have hne_sA2 : Real.sqrt (rectAval e / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
            have hne_AB : rectAval e + rectBval e ≠ 0 := ne_of_gt (by linarith)
            have hne_sAB : Real.sqrt (rectAval e + rectBval e) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
            field_simp [hne_m, hne_sm, hne_A, hne_sA, hne_sA2, hne_AB, hne_sAB]
            ring
          · exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
      exact hgen rectList68 fun _ h => h
    rw [h_alg1, h_alg2, h_alg3, h_alg4] at htotal
    exact htotal
  have hev_smt : ∀ᶠ n : ℕ in atTop,
      (∫ X, smtLength n X ∂configMeasure n) / Real.sqrt (n : ℝ) ≤ U n := by
    filter_upwards [hev_le, eventually_ge_atTop 1] with n hle hn
    have hmono : ∫ X, smtLength n X ∂configMeasure n ≤ ∫ X, mstLength n X ∂configMeasure n :=
      integral_mono (smtLength_integrable n hn) (mstLength_integrable n hn)
        (fun X => smtLength_le_mstLength hn X)
    exact le_trans (div_le_div_of_nonneg_right hmono (Real.sqrt_nonneg _)) hle
  unfold smtConst2D
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (∫ X, smtLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) := by
    refine ⟨0, fun a ha => ?_⟩
    have hnn : ∀ᶠ n : ℕ in atTop,
        (0 : ℝ) ≤ (∫ X, smtLength n X ∂configMeasure n) / Real.sqrt (n : ℝ) :=
      Filter.Eventually.of_forall fun n =>
        div_nonneg (integral_nonneg fun X => smtLength_nonneg n X) (Real.sqrt_nonneg _)
    rcases (hnn.and ha).exists with ⟨_, h1, h2⟩
    exact le_trans h1 h2
  have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop U := hU_tend.isBoundedUnder_le
  calc Filter.limsup (fun n : ℕ => (∫ X, smtLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) atTop
      ≤ Filter.limsup U atTop := Filter.limsup_le_limsup hev_smt hcob hbd
    _ = 1 / Real.sqrt 2 -
        (Real.sqrt Real.pi / 288) *
          (rectList68.map fun e =>
            1 / (rectAval e * Real.sqrt (rectAval e)) -
            1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum :=
      hU_tend.limsup_eq

end SMT2DUB
