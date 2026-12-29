module

public import SMT2DUB.LeftProbeGain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace SMT2DUB

private lemma rect_entry_gain_ge {e : RectEntry} (he : rectCheckOne e = true) :
    ((e.pVal - e.qVal : Nat) : ℝ) / 10000000 ≤
      1 / (rectAval e * Real.sqrt (rectAval e)) -
      1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e)) := by
  have hx := rectCheckOne_extract he
  have hApos : 0 < rectAval e := rectAval_pos he
  have hBpos : 0 < rectBval e := rectBval_pos he
  have hABpos : 0 < rectAval e + rectBval e := by linarith
  have hqp : e.qVal < e.pVal := hx.2.2.2.2.2.2.2.2.2.2.2.1
  have hp_nat := hx.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_nat := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hp_real : ((e.pVal : ℝ) / 10000000) ^ 2 * (rectAval e) ^ 3 ≤ 1 := by
    have hnat : ((e.pVal : ℝ) ^ 2) * ((rectAnum e.iu : ℝ) ^ 3) ≤
        ((10000000 : ℝ) ^ 2) * ((rectAden : ℝ) ^ 3) := by
      have h' : (e.pVal * e.pVal * (rectAnum e.iu * rectAnum e.iu * rectAnum e.iu) : ℝ) ≤
          ((10000000 * 10000000) * (rectAden * rectAden * rectAden) : ℝ) := by
        exact_mod_cast hp_nat
      linarith [show (e.pVal : ℝ) ^ 2 * (rectAnum e.iu : ℝ) ^ 3 =
          e.pVal * e.pVal * (rectAnum e.iu * rectAnum e.iu * rectAnum e.iu) by ring,
        show (10000000 : ℝ) ^ 2 * (rectAden : ℝ) ^ 3 =
          (10000000 * 10000000) * (rectAden * rectAden * rectAden) by ring]
    unfold rectAval
    have hden_pos : (0 : ℝ) < (rectAden : ℝ) := by unfold rectAden; norm_num
    rw [div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
    exact hnat
  have hAB_eq : rectAval e + rectBval e =
      ((rectAnum e.iu + 180000 * ((e.ax0 - e.ax1) * (e.y1 - e.y0)) : Nat) : ℝ) / (rectAden : ℝ) := by
    unfold rectAval rectBval rectAden
    push_cast
    ring
  have hq_real : 1 ≤ ((e.qVal : ℝ) / 10000000) ^ 2 * (rectAval e + rectBval e) ^ 3 := by
    set abNum : Nat := rectAnum e.iu + 180000 * ((e.ax0 - e.ax1) * (e.y1 - e.y0))
    have hnat : ((10000000 : ℝ) ^ 2) * ((rectAden : ℝ) ^ 3) ≤
        ((e.qVal : ℝ) ^ 2) * ((abNum : ℝ) ^ 3) := by
      have h' : (((10000000 * 10000000) * (rectAden * rectAden * rectAden) : Nat) : ℝ) ≤
          ((e.qVal * e.qVal * (abNum * abNum * abNum) : Nat) : ℝ) := by
        exact_mod_cast hq_nat
      push_cast at h'
      linarith [show (e.qVal : ℝ) ^ 2 * (abNum : ℝ) ^ 3 =
          e.qVal * e.qVal * (abNum * abNum * abNum) by ring,
        show (10000000 : ℝ) ^ 2 * (rectAden : ℝ) ^ 3 =
          (10000000 * 10000000) * (rectAden * rectAden * rectAden) by ring]
    rw [hAB_eq]
    have hden_pos : (0 : ℝ) < (rectAden : ℝ) := by unfold rectAden; norm_num
    rw [div_pow, div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact hnat
  have hp_le : (e.pVal : ℝ) / 10000000 ≤ 1 / (rectAval e * Real.sqrt (rectAval e)) := by
    have hsq_eq : (1 / (rectAval e * Real.sqrt (rectAval e))) ^ 2 = 1 / (rectAval e) ^ 3 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hApos)]
      ring
    have hsq_le : ((e.pVal : ℝ) / 10000000) ^ 2 ≤ (1 / (rectAval e * Real.sqrt (rectAval e))) ^ 2 := by
      rw [hsq_eq, le_div_iff₀ (by positivity)]
      exact hp_real
    have hnn1 : 0 ≤ (e.pVal : ℝ) / 10000000 := by positivity
    have hnn2 : 0 ≤ 1 / (rectAval e * Real.sqrt (rectAval e)) := by positivity
    nlinarith [sq_nonneg ((e.pVal : ℝ) / 10000000 - 1 / (rectAval e * Real.sqrt (rectAval e)))]
  have hq_ge : 1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e)) ≤
      (e.qVal : ℝ) / 10000000 := by
    have hsq_eq : (1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))) ^ 2 =
        1 / (rectAval e + rectBval e) ^ 3 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hABpos)]
      ring
    have hsq_le : (1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))) ^ 2 ≤
        ((e.qVal : ℝ) / 10000000) ^ 2 := by
      rw [hsq_eq, div_le_iff₀ (by positivity)]
      linarith
    have hnn1 : 0 ≤ 1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e)) := by positivity
    have hnn2 : 0 ≤ (e.qVal : ℝ) / 10000000 := by positivity
    nlinarith [sq_nonneg (1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e)) -
      (e.qVal : ℝ) / 10000000)]
  rw [Nat.cast_sub (le_of_lt hqp)]
  linarith

private lemma rectGainSum_le_exact_sum (L : List RectEntry) (hall : ∀ e ∈ L, rectCheckOne e = true) :
    (rectGainSum L : ℝ) / 10000000 ≤
      (L.map fun e =>
        1 / (rectAval e * Real.sqrt (rectAval e)) -
        1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum := by
  induction L with
  | nil => simp [rectGainSum]
  | cons e rest ih =>
    rcases e with ⟨iu, iv, ax0, ax1, y0, y1, p, q⟩
    simp only [rectGainSum, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    have h1 := rect_entry_gain_ge (hall _ (List.mem_cons_self ..))
    have h2 := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
    exact add_le_add h1 h2

theorem c112a_le_bound :
    smtConst2D ≤ (6987 : ℝ) / 10000 := by
  have hmain := smtConst2D_le_one_step_probe
  have hgain : (13662095 : ℝ) / 10000000 ≤
      (rectList68.map fun e =>
        1 / (rectAval e * Real.sqrt (rectAval e)) -
        1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum := by
    have hsum := rectGainSum_le_exact_sum rectList68 (List.all_eq_true.mp thm_rect68_all_ok)
    rw [thm_rect68_gain_sum] at hsum
    exact_mod_cast hsum
  have hinv_sqrt2 : 1 / Real.sqrt 2 ≤ 7071068 / 10000000 := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hsq : (10000000 : ℝ) ^ 2 ≤ (7071068 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [sq_nonneg (10000000 - 7071068 * Real.sqrt 2)]
  have hsqrt_pi : (1772453 : ℝ) / 1000000 ≤ Real.sqrt Real.pi := by
    have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    rw [Real.le_sqrt (by norm_num) (le_of_lt Real.pi_pos)]
    norm_num; linarith
  have hprod : ((1772453 : ℝ) / 1000000 / 288) * ((13662095 : ℝ) / 10000000) ≤
      (Real.sqrt Real.pi / 288) *
        (rectList68.map fun e =>
          1 / (rectAval e * Real.sqrt (rectAval e)) -
          1 / ((rectAval e + rectBval e) * Real.sqrt (rectAval e + rectBval e))).sum := by
    exact mul_le_mul (by linarith) hgain (by norm_num) (by positivity)
  have hnum : (7071068 : ℝ) / 10000000 -
      ((1772453 : ℝ) / 1000000 / 288) * ((13662095 : ℝ) / 10000000) ≤ (6987 : ℝ) / 10000 := by
    have hnat : ((7071068 * 288000000000 : Nat) : ℝ) ≤
        ((6987 * 288000000000000 + 1772453 * 13662095 * 1000 : Nat) : ℝ) := by
      exact_mod_cast thm_rect68_final_bound_6987
    push_cast at hnat
    linarith
  linarith

end SMT2DUB
