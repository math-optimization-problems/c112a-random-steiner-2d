module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Data.List.Sort
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


@[expose] public section

namespace SMT2DUB

open Finset BigOperators MeasureTheory
open scoped Classical

noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

noncomputable def treeWeight (n : ℕ) (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decRel T.Adj
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    if T.Adj p.1 p.2 then dist2 (X p.1) (X p.2) else 0

noncomputable def mstLength (n : ℕ) (X : Fin n → ℝ × ℝ) : ℝ :=
  sInf {w : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ w = treeWeight n X T}

noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable def configMeasure (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => unitSquareMeasure

def joinPts {n m : ℕ} (X : Fin n → ℝ × ℝ) (S : Fin m → ℝ × ℝ) : Fin (n + m) → ℝ × ℝ :=
  fun k => if h : k.1 < n then X ⟨k.1, h⟩ else S ⟨k.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩

noncomputable def smtLength (n : ℕ) (X : Fin n → ℝ × ℝ) : ℝ :=
  sInf {w : ℝ | ∃ (m : ℕ) (S : Fin m → ℝ × ℝ) (T : SimpleGraph (Fin (n + m))),
    T.IsTree ∧ w = treeWeight (n + m) (joinPts X S) T}

noncomputable def smtConst2D : ℝ :=
  Filter.limsup (fun n : ℕ => (∫ X, smtLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) Filter.atTop


lemma dist2_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q := Real.sqrt_nonneg _

lemma dist2_symm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  unfold dist2; congr 1; ring

lemma dist2_self (p : ℝ × ℝ) : dist2 p p = 0 := by
  unfold dist2; simp

lemma dist2_le_sqrt_two {p q : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hq : q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1) :
    dist2 p q ≤ Real.sqrt 2 := by
  unfold dist2
  apply Real.sqrt_le_sqrt
  have h1 : (p.1 - q.1) ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have h2 : (p.2 - q.2) ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  linarith

lemma treeWeight_nonneg (n : ℕ) (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) :
    0 ≤ treeWeight n X T := by
  unfold treeWeight
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · exact dist2_nonneg _ _
  · exact le_rfl

lemma mstLength_le_treeWeight {n : ℕ} (X : Fin n → ℝ × ℝ) {T : SimpleGraph (Fin n)}
    (hT : T.IsTree) : mstLength n X ≤ treeWeight n X T := by
  unfold mstLength
  refine csInf_le ⟨0, ?_⟩ ⟨T, hT, rfl⟩
  rintro w ⟨T', _, rfl⟩
  exact treeWeight_nonneg n X T'

lemma mstLength_nonneg (n : ℕ) (X : Fin n → ℝ × ℝ) : 0 ≤ mstLength n X := by
  unfold mstLength
  by_cases hne : ({w : ℝ | ∃ T : SimpleGraph (Fin n), T.IsTree ∧ w = treeWeight n X T}).Nonempty
  · exact le_csInf hne fun w ⟨T, _, hw⟩ => hw ▸ treeWeight_nonneg n X T
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

instance instIsProbabilityMeasureUnitIcc :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [isProbabilityMeasure_iff, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

instance instIsProbabilityMeasureUnitSquare :
    IsProbabilityMeasure unitSquareMeasure := by
  unfold unitSquareMeasure
  infer_instance

instance instIsProbabilityMeasureConfig (n : ℕ) :
    IsProbabilityMeasure (configMeasure n) := by
  unfold configMeasure
  infer_instance

lemma unitSquareMeasure_mem_ae :
    ∀ᵐ p ∂unitSquareMeasure, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitSquareMeasure
  have hcov : ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have hprod : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
    rw [measure_compl (measurableSet_Icc.prod measurableSet_Icc) (measure_ne_top _ _),
        measure_univ, hcov, tsub_self]
  have hset : {p : ℝ × ℝ | ¬ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)} =
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hset]
  exact hprod

lemma configMeasure_mem_ae (n : ℕ) :
    ∀ᵐ X ∂configMeasure n, ∀ i : Fin n, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hmap : Measure.map (fun X : Fin n → ℝ × ℝ => X i) (configMeasure n) = unitSquareMeasure :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin n => unitSquareMeasure) i |>.map_eq
  have hm : Measurable (fun X : Fin n → ℝ × ℝ => X i) := measurable_pi_apply i
  have h0 : (configMeasure n) ((fun X : Fin n → ℝ × ℝ => X i) ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ) = 0 := by
    rw [← Measure.map_apply hm (measurableSet_Icc.prod measurableSet_Icc).compl, hmap]
    exact ae_iff.mp unitSquareMeasure_mem_ae
  have hset : {X : Fin n → ℝ × ℝ | ¬ ((X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1)} =
      (fun X : Fin n → ℝ × ℝ => X i) ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [ae_iff, hset]
  exact h0


private lemma continuous_dist2_pair {n : ℕ} (a b : Fin n) :
    Continuous (fun X : Fin n → ℝ × ℝ => dist2 (X a) (X b)) := by
  unfold dist2
  have ha1 : Continuous (fun X : Fin n → ℝ × ℝ => (X a).1) := continuous_fst.comp (continuous_apply a)
  have hb1 : Continuous (fun X : Fin n → ℝ × ℝ => (X b).1) := continuous_fst.comp (continuous_apply b)
  have ha2 : Continuous (fun X : Fin n → ℝ × ℝ => (X a).2) := continuous_snd.comp (continuous_apply a)
  have hb2 : Continuous (fun X : Fin n → ℝ × ℝ => (X b).2) := continuous_snd.comp (continuous_apply b)
  exact (((ha1.sub hb1).pow 2).add ((ha2.sub hb2).pow 2)).sqrt

private lemma continuous_treeWeight (n : ℕ) (T : SimpleGraph (Fin n)) :
    Continuous (fun X : Fin n → ℝ × ℝ => treeWeight n X T) := by
  unfold treeWeight
  have hsum : ∀ s : Finset (Fin n × Fin n),
      Continuous (fun X : Fin n → ℝ × ℝ => ∑ p ∈ s, if T.Adj p.1 p.2 then dist2 (X p.1) (X p.2) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin n → ℝ × ℝ => (0 : ℝ))
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      refine Continuous.add ?_ ih
      by_cases h : T.Adj a.1 a.2
      · simp only [h, ↓reduceIte]; exact continuous_dist2_pair a.1 a.2
      · simp only [h, ↓reduceIte]; exact continuous_const
  exact hsum _

lemma continuous_mstLength (n : ℕ) (hn : 0 < n) :
    Continuous (fun X : Fin n → ℝ × ℝ => mstLength n X) := by
  let trees : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun T => T.IsTree
  have hne : trees.Nonempty := by
    refine ⟨SimpleGraph.pathGraph n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)
  have heq : (fun X : Fin n → ℝ × ℝ => mstLength n X) =
      fun X => trees.inf' hne (fun T => treeWeight n X T) := by
    funext X
    unfold mstLength
    apply le_antisymm
    · rcases Finset.exists_mem_eq_inf' hne (fun T => treeWeight n X T) with ⟨T0, hT0, hval⟩
      rw [hval]
      exact mstLength_le_treeWeight X (Finset.mem_filter.mp hT0).2
    · refine le_csInf ⟨treeWeight n X (SimpleGraph.pathGraph n), SimpleGraph.pathGraph n,
        SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn), rfl⟩ ?_
      rintro w ⟨T, hT, rfl⟩
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  rw [heq]
  have hcont : ∀ (s : Finset (SimpleGraph (Fin n))) (hs : s.Nonempty),
      Continuous (fun X => s.inf' hs (fun T => treeWeight n X T)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs (by simp)
    | insert a t ha ih =>
      intro _
      by_cases ht : t.Nonempty
      · have hfn : (fun X => (insert a t).inf' (Finset.insert_nonempty a t) (fun T => treeWeight n X T)) =
            fun X => min (treeWeight n X a) (t.inf' ht (fun T => treeWeight n X T)) := by
          funext X; exact Finset.inf'_insert ht _
        rw [hfn]
        exact (continuous_treeWeight n a).min (ih ht)
      · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst ht0
        simpa using continuous_treeWeight n a
  exact hcont trees hne

lemma mstLength_le_bound_on_unitSquare {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ)
    (hX : ∀ i, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1) :
    mstLength n X ≤ (n * n : ℝ) * Real.sqrt 2 := by
  have hT : (SimpleGraph.pathGraph n).IsTree := SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn)
  calc mstLength n X ≤ treeWeight n X (SimpleGraph.pathGraph n) := mstLength_le_treeWeight X hT
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), Real.sqrt 2 := by
        unfold treeWeight
        refine Finset.sum_le_sum fun p _ => ?_
        split_ifs
        · exact dist2_le_sqrt_two (hX p.1) (hX p.2)
        · exact Real.sqrt_nonneg 2
    _ ≤ (n * n : ℝ) * Real.sqrt 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg 2)
        have hc : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card ≤ n * n := by
          calc _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
            _ = n * n := by simp
        exact_mod_cast hc

lemma mstLength_integrable (n : ℕ) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ × ℝ => mstLength n X) (configMeasure n) := by
  refine Integrable.mono' (integrable_const ((n * n : ℝ) * Real.sqrt 2))
    (continuous_mstLength n hn).aestronglyMeasurable ?_
  filter_upwards [configMeasure_mem_ae n] with X hX
  rw [Real.norm_of_nonneg (mstLength_nonneg n X)]
  exact mstLength_le_bound_on_unitSquare hn X hX

lemma smtLength_le_treeWeight {n m : ℕ} (X : Fin n → ℝ × ℝ) (S : Fin m → ℝ × ℝ)
    {T : SimpleGraph (Fin (n + m))} (hT : T.IsTree) :
    smtLength n X ≤ treeWeight (n + m) (joinPts X S) T := by
  unfold smtLength
  refine csInf_le ⟨0, ?_⟩ ⟨m, S, T, hT, rfl⟩
  rintro w ⟨m', S', T', _, rfl⟩
  exact treeWeight_nonneg _ _ _

lemma smtLength_nonneg (n : ℕ) (X : Fin n → ℝ × ℝ) : 0 ≤ smtLength n X := by
  unfold smtLength
  by_cases hne : ({w : ℝ | ∃ (m : ℕ) (S : Fin m → ℝ × ℝ) (T : SimpleGraph (Fin (n + m))),
      T.IsTree ∧ w = treeWeight (n + m) (joinPts X S) T}).Nonempty
  · exact le_csInf hne fun w ⟨_, _, _, _, hw⟩ => hw ▸ treeWeight_nonneg _ _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

lemma smtLength_le_mstLength {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ) :
    smtLength n X ≤ mstLength n X := by
  unfold mstLength
  refine le_csInf ?_ ?_
  · exact ⟨treeWeight n X (SimpleGraph.pathGraph n), SimpleGraph.pathGraph n,
      SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn), rfl⟩
  · rintro w ⟨T, hT, rfl⟩
    have hjoin : joinPts X (Fin.elim0 : Fin 0 → ℝ × ℝ) = X := by
      funext k; simp [joinPts]
    have hle := smtLength_le_treeWeight X (Fin.elim0 : Fin 0 → ℝ × ℝ) hT
    simpa [hjoin] using hle

lemma upperSemicontinuous_smtLength (n : ℕ) (hn : 0 < n) :
    UpperSemicontinuous (smtLength n) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro X hX
  have hne : ({w : ℝ | ∃ (m : ℕ) (S : Fin m → ℝ × ℝ) (T : SimpleGraph (Fin (n + m))),
      T.IsTree ∧ w = treeWeight (n + m) (joinPts X S) T}).Nonempty := by
    refine ⟨treeWeight n X (SimpleGraph.pathGraph n), 0, Fin.elim0, SimpleGraph.pathGraph n,
      SimpleGraph.isTree_pathGraph.mpr (Nat.ne_of_gt hn), ?_⟩
    have hjoin : joinPts X (Fin.elim0 : Fin 0 → ℝ × ℝ) = X := by
      funext k; simp [joinPts]
    simp [hjoin]
  have hbdd : BddBelow {w : ℝ | ∃ (m : ℕ) (S : Fin m → ℝ × ℝ) (T : SimpleGraph (Fin (n + m))),
      T.IsTree ∧ w = treeWeight (n + m) (joinPts X S) T} := by
    refine ⟨0, ?_⟩
    rintro w ⟨_, _, _, _, rfl⟩
    exact treeWeight_nonneg _ _ _
  rcases (csInf_lt_iff hbdd hne).mp hX with
    ⟨w, ⟨m, S, T, hT, rfl⟩, hlt⟩
  have hcont : Continuous (fun X' : Fin n → ℝ × ℝ => treeWeight (n + m) (joinPts X' S) T) :=
    (continuous_treeWeight (n + m) T).comp (continuous_pi fun k => by
      dsimp only [joinPts]
      split_ifs
      · exact continuous_apply _
      · exact continuous_const)
  have hmem : {X' : Fin n → ℝ × ℝ | treeWeight (n + m) (joinPts X' S) T < y} ∈ nhds X :=
    (isOpen_Iio.preimage hcont).mem_nhds hlt
  exact Filter.mem_of_superset hmem fun X' hX' => lt_of_le_of_lt (smtLength_le_treeWeight X' S hT) hX'

lemma smtLength_integrable (n : ℕ) (hn : 0 < n) :
    Integrable (fun X : Fin n → ℝ × ℝ => smtLength n X) (configMeasure n) := by
  refine Integrable.mono' (integrable_const ((n * n : ℝ) * Real.sqrt 2))
    (upperSemicontinuous_smtLength n hn).measurable.aestronglyMeasurable ?_
  filter_upwards [configMeasure_mem_ae n] with X hX
  rw [Real.norm_of_nonneg (smtLength_nonneg n X)]
  exact le_trans (smtLength_le_mstLength hn X) (mstLength_le_bound_on_unitSquare hn X hX)


def lexLE {n : ℕ} (X : Fin n → ℝ × ℝ) (i j : Fin n) : Prop :=
  (X i).1 < (X j).1 ∨ ((X i).1 = (X j).1 ∧ i.1 ≤ j.1)

lemma lexLE_refl {n : ℕ} (X : Fin n → ℝ × ℝ) (i : Fin n) : lexLE X i i :=
  Or.inr ⟨rfl, le_rfl⟩

lemma lexLE_trans {n : ℕ} (X : Fin n → ℝ × ℝ) {a b c : Fin n}
    (h1 : lexLE X a b) (h2 : lexLE X b c) : lexLE X a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

lemma lexLE_antisymm {n : ℕ} (X : Fin n → ℝ × ℝ) {a b : Fin n}
    (h1 : lexLE X a b) (h2 : lexLE X b a) : a = b := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · exact absurd (e2 ▸ h1) (lt_irrefl _)
  · exact absurd (e1 ▸ h2) (lt_irrefl _)
  · exact Fin.ext (le_antisymm l1 l2)

lemma lexLE_total {n : ℕ} (X : Fin n → ℝ × ℝ) (a b : Fin n) : lexLE X a b ∨ lexLE X b a := by
  rcases lt_trichotomy (X a).1 (X b).1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.1 b.1 with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

def threshGraph {n : ℕ} (X : Fin n → ℝ × ℝ) (r : ℝ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ dist2 (X u) (X v) ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, dist2_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma threshGraph_mono {n : ℕ} (X : Fin n → ℝ × ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    threshGraph X r₁ ≤ threshGraph X r₂ :=
  fun _ _ h => ⟨h.1, le_trans h.2 hr⟩

def isLeftmostIn {n : ℕ} (X : Fin n → ℝ × ℝ) (G : SimpleGraph (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, G.Reachable i j → lexLE X i j

def isLeftmost {n : ℕ} (X : Fin n → ℝ × ℝ) (r : ℝ) (i : Fin n) : Prop :=
  isLeftmostIn X (threshGraph X r) i

lemma isLeftmostIn_anti {n : ℕ} (X : Fin n → ℝ × ℝ) {G₁ G₂ : SimpleGraph (Fin n)}
    (h : G₁ ≤ G₂) {i : Fin n} (hi : isLeftmostIn X G₂ i) : isLeftmostIn X G₁ i :=
  fun j hj => hi j (hj.mono h)

lemma isLeftmost_anti {n : ℕ} (X : Fin n → ℝ × ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {i : Fin n} (hi : isLeftmost X r₂ i) : isLeftmost X r₁ i :=
  isLeftmostIn_anti X (threshGraph_mono X hr) hi

private lemma exists_lex_min_in_finset {n : ℕ} (X : Fin n → ℝ × ℝ) (s : Finset (Fin n))
    (hs : s.Nonempty) : ∃ m ∈ s, ∀ j ∈ s, lexLE X m j := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨m, hm, hmin⟩
      rcases lexLE_total X a m with h | h
      · refine ⟨a, Finset.mem_insert_self a t, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact lexLE_refl X _
        · exact lexLE_trans X h (hmin j hjt)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact h
        · exact hmin j hjt
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨a, Finset.mem_singleton_self a, fun j hj => by rw [Finset.mem_singleton.mp hj]; exact lexLE_refl X a⟩

private lemma exists_comp_min {n : ℕ} (X : Fin n → ℝ × ℝ) (G : SimpleGraph (Fin n)) (u : Fin n) :
    ∃ m : Fin n, G.Reachable u m ∧ isLeftmostIn X G m := by
  classical
  let comp : Finset (Fin n) := Finset.univ.filter fun j => G.Reachable u j
  have hne : comp.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
  rcases exists_lex_min_in_finset X comp hne with ⟨m, hm, hmin⟩
  have hum : G.Reachable u m := (Finset.mem_filter.mp hm).2
  refine ⟨m, hum, fun j hmj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hum.trans hmj⟩)⟩

private lemma addEdge_reachable_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v a b : Fin n) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable a b ↔
      G.Reachable a b ∨ (G.Reachable a u ∧ G.Reachable v b) ∨ (G.Reachable a v ∧ G.Reachable u b) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y z hxy _ ih =>
      have hstep : G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y) := by
        rcases hxy with hG | hE
        · exact Or.inl hG.reachable
        · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
          rcases hE.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
          · exact Or.inr (Or.inr ⟨.refl _, .refl _⟩)
      rcases hstep with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases ih with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h2a, h2b⟩)
      · exact Or.inr (Or.inl ⟨h1a, h1b.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2b⟩)
      · exact Or.inl (h1a.trans h2b)
      · exact Or.inr (Or.inr ⟨h1a, h1b.trans h2⟩)
      · exact Or.inl (h1a.trans h2b)
      · exact Or.inr (Or.inr ⟨h1a, h2b⟩)
  · intro h
    have hle : G ≤ G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} := le_sup_left
    by_cases huv : u = v
    · subst huv
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h.mono hle
      · exact (h1.trans h2).mono hle
      · exact (h1.trans h2).mono hle
    · have hadj : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
        Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, huv])
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h.mono hle
      · exact (h1.mono hle).trans (hadj.reachable.trans (h2.mono hle))
      · exact (h1.mono hle).trans (hadj.symm.reachable.trans (h2.mono hle))

private lemma treeWeight_addEdge {n : ℕ} (X : Fin n → ℝ × ℝ) (F : SimpleGraph (Fin n))
    {u v : Fin n} (huv : u < v) (hnot : ¬ F.Adj u v) :
    treeWeight n X (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) =
      treeWeight n X F + dist2 (X u) (X v) := by
  unfold treeWeight
  have hmem : (u, v) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hadj_uv : (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v :=
    Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, ne_of_lt huv])
  simp only [hadj_uv, hnot, ↓reduceIte, zero_add]
  rw [add_comm (dist2 (X u) (X v))]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Finset.mem_erase.mp hp with ⟨hne, hlt⟩
  have hplt : p.1 < p.2 := (Finset.mem_filter.mp hlt).2
  have hiff : (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj p.1 p.2 ↔ F.Adj p.1 p.2 := by
    constructor
    · rintro (hF | hE)
      · exact hF
      · rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hE
        rcases hE.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (Prod.ext h1 h2) hne
        · exfalso; exact absurd (lt_trans (h1 ▸ hplt) (h2 ▸ huv)) (lt_irrefl _)
    · exact Or.inl
  by_cases hF : F.Adj p.1 p.2 <;> simp [hiff, hF]

private lemma card_edgeSet_addEdge {n : ℕ} (F : SimpleGraph (Fin n))
    {u v : Fin n} (hne : u ≠ v) (hnot : ¬ F.Adj u v) :
    Nat.card (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet = Nat.card F.edgeSet + 1 := by
  classical
  have hset : (F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).edgeSet = insert s(u, v) F.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (hF | ⟨heq, _⟩)
        · exact Or.inr hF
        · exact Or.inl heq
      · rintro (heq | hF)
        · refine Or.inr ⟨heq, ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        · exact Or.inl hF
  have hnotmem : s(u, v) ∉ F.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hnot
  rw [hset, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card (insert s(u, v) F.edgeSet : Set (Sym2 (Fin n))) =
      (insert s(u, v) F.edgeSet).toFinset.card := (Set.toFinset_card _).symm
  have h2 : Fintype.card F.edgeSet = F.edgeSet.toFinset.card := (Set.toFinset_card _).symm
  rw [h1, h2, Set.toFinset_insert, Finset.card_insert_of_notMem (by simpa using hnotmem)]

private lemma le_integral_leftmost_of_lt {n : ℕ} (X : Fin n → ℝ × ℝ) (m : Fin n) (w : ℝ)
    (hw0 : 0 ≤ w) (hw2 : w ≤ Real.sqrt 2)
    (hlm : ∀ r : ℝ, 0 ≤ r → r < w → isLeftmost X r m) :
    w ≤ ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r m then (1 : ℝ) else 0) := by
  classical
  have hanti : Antitone (fun r : ℝ => if isLeftmost X r m then (1 : ℝ) else 0) := by
    intro a b hab
    by_cases hb : isLeftmost X b m
    · have ha : isLeftmost X a m := isLeftmost_anti X hab hb
      simp [ha, hb]
    · by_cases ha : isLeftmost X a m <;> simp [ha, hb]
  have hint : IntervalIntegrable (fun r : ℝ => if isLeftmost X r m then (1 : ℝ) else 0) volume 0 (Real.sqrt 2) :=
    hanti.intervalIntegrable
  have hint1 : IntervalIntegrable (fun r : ℝ => if isLeftmost X r m then (1 : ℝ) else 0) volume 0 w :=
    hanti.intervalIntegrable
  have hint2 : IntervalIntegrable (fun r : ℝ => if isLeftmost X r m then (1 : ℝ) else 0) volume w (Real.sqrt 2) :=
    hanti.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnn : 0 ≤ ∫ r in w..Real.sqrt 2, (if isLeftmost X r m then (1 : ℝ) else 0) :=
    intervalIntegral.integral_nonneg hw2 fun r _ => by split_ifs <;> norm_num
  have hfirst : w ≤ ∫ r in (0 : ℝ)..w, (if isLeftmost X r m then (1 : ℝ) else 0) := by
    have heq : ∫ r in (0 : ℝ)..w, (if isLeftmost X r m then (1 : ℝ) else 0) =
        ∫ _r in (0 : ℝ)..w, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ r ∂volume, r ≠ w := by
        rw [ae_iff]; simp
      filter_upwards [hne] with r hr hmem
      rw [Set.uIoc_of_le hw0] at hmem
      have hlt : r < w := lt_of_le_of_ne hmem.2 hr
      have h0 : 0 ≤ r := le_of_lt hmem.1
      simp [hlm r h0 hlt]
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  linarith

theorem mstLength_le_sum_leftmost {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ × ℝ)
    (hX : ∀ i, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1) :
    mstLength n X ≤
      ∑ i : Fin n, ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r i then (1 : ℝ) else 0) := by
  classical
  let rawPairs : List (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).toList
  let cmp : (Fin n × Fin n) → (Fin n × Fin n) → Bool :=
    fun a b => decide (dist2 (X a.1) (X a.2) ≤ dist2 (X b.1) (X b.2))
  let sortedPairs : List (Fin n × Fin n) := rawPairs.mergeSort cmp
  have hperm : sortedPairs.Perm rawPairs := List.mergeSort_perm rawPairs cmp
  have hsorted : sortedPairs.Pairwise (fun a b => dist2 (X a.1) (X a.2) ≤ dist2 (X b.1) (X b.2)) := by
    have hp := List.pairwise_mergeSort (le := cmp)
      (by intro a b c hab hbc; exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (by intro a b; rcases le_total (dist2 (X a.1) (X a.2)) (dist2 (X b.1) (X b.2)) with h | h <;>
            simp [cmp, h])
      rawPairs
    exact hp.imp fun h => of_decide_eq_true h
  have hmem_all : ∀ u v : Fin n, u < v → (u, v) ∈ sortedPairs := fun u v huv =>
    hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))
  have hall_lt : ∀ p ∈ sortedPairs, p.1 < p.2 := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp (hperm.mem_iff.mp hp))).2
  have hKruskal : ∀ (L : List (Fin n × Fin n)) (F H : SimpleGraph (Fin n)) (D : Finset (Fin n)),
      (∀ p ∈ L, p.1 < p.2) →
      L.Pairwise (fun a b => dist2 (X a.1) (X a.2) ≤ dist2 (X b.1) (X b.2)) →
      (∀ u v : Fin n, u < v → H.Adj u v ∨ (u, v) ∈ L) →
      (∀ a b, F.Reachable a b ↔ H.Reachable a b) →
      (∀ i, i ∈ D ↔ ¬ isLeftmostIn X H i) →
      Nat.card F.edgeSet = D.card →
      (treeWeight n X F ≤ ∑ i ∈ D, ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r i then (1 : ℝ) else 0)) →
      ∃ F' : SimpleGraph (Fin n),
        (∀ a b, F'.Reachable a b) ∧
        Nat.card F'.edgeSet + 1 = n ∧
        treeWeight n X F' ≤ ∑ i : Fin n, ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r i then (1 : ℝ) else 0) := by
    intro L
    induction L with
    | nil =>
      intro F H D _ _ hcov hreach hD hcard hwt
      have hH_top : ∀ a b : Fin n, H.Reachable a b := fun a b => by
        rcases lt_trichotomy a b with h | rfl | h
        · rcases hcov a b h with hadj | hmem
          · exact hadj.reachable
          · exact nomatch hmem
        · exact .refl a
        · rcases hcov b a h with hadj | hmem
          · exact hadj.symm.reachable
          · exact nomatch hmem
      have hF_conn : ∀ a b : Fin n, F.Reachable a b := fun a b => (hreach a b).mpr (hH_top a b)
      have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      rcases exists_lex_min_in_finset X Finset.univ hne_fin with ⟨i0, _, hi0_min⟩
      have hD_eq : D = Finset.univ.erase i0 := by
        ext i
        rw [hD, Finset.mem_erase, and_iff_left (Finset.mem_univ i)]
        constructor
        · intro hnot rfl; exact hnot (fun j _ => hi0_min j (Finset.mem_univ j))
        · intro hne hlm
          exact hne (lexLE_antisymm X (hlm i0 (hH_top i i0)) (hi0_min i (Finset.mem_univ i)))
      refine ⟨F, hF_conn, ?_, ?_⟩
      · rw [hcard, hD_eq, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
        omega
      · refine le_trans hwt (Finset.sum_le_univ_sum_of_nonneg fun i => ?_)
        exact intervalIntegral.integral_nonneg (Real.sqrt_nonneg 2) fun r _ => by split_ifs <;> norm_num
    | cons e rest ih =>
      intro F H D hlt hpw hcov hreach hD hcard hwt
      rcases e with ⟨u, v⟩
      have huv : u < v := hlt (u, v) (List.mem_cons_self ..)
      have hlt_rest : ∀ p ∈ rest, p.1 < p.2 := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
      rcases List.pairwise_cons.mp hpw with ⟨hle_rest, hpw_rest⟩
      let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hcov' : ∀ a b : Fin n, a < b → H'.Adj a b ∨ (a, b) ∈ rest := fun a b hab => by
        rcases hcov a b hab with hH | hmem
        · exact Or.inl (Or.inl hH)
        · rcases List.mem_cons.mp hmem with heq | hmem_r
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact Or.inl (Or.inr (by simp [SimpleGraph.fromEdgeSet_adj, ne_of_lt hab]))
          · exact Or.inr hmem_r
      by_cases hconn : F.Reachable u v
      ·
        have hH_uv : H.Reachable u v := (hreach u v).mp hconn
        have hreach_H' : ∀ a b, H'.Reachable a b ↔ H.Reachable a b := fun a b => by
          rw [addEdge_reachable_iff]
          constructor
          · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact h
            · exact h1.trans (hH_uv.trans h2)
            · exact h1.trans (hH_uv.symm.trans h2)
          · exact Or.inl
        have hD' : ∀ i, i ∈ D ↔ ¬ isLeftmostIn X H' i := fun i => by
          rw [hD]; simp only [isLeftmostIn, hreach_H']
        exact ih F H' D hlt_rest hpw_rest hcov' (fun a b => (hreach a b).trans (hreach_H' a b).symm) hD' hcard hwt
      ·
        have hH_not : ¬ H.Reachable u v := fun h => hconn ((hreach u v).mpr h)
        have hF_notAdj : ¬ F.Adj u v := fun h => hconn h.reachable
        let F' := F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hreach' : ∀ a b, F'.Reachable a b ↔ H'.Reachable a b := fun a b => by
          rw [addEdge_reachable_iff, addEdge_reachable_iff]
          simp only [hreach]
        rcases exists_comp_min X H u with ⟨mu, hmu_r, hmu_lm⟩
        rcases exists_comp_min X H v with ⟨mv, hmv_r, hmv_lm⟩
        have hmu_ne_mv : mu ≠ mv := fun heq => hH_not (hmu_r.trans (heq ▸ hmv_r.symm))
        have hex_drop : ∃ m : Fin n, isLeftmostIn X H m ∧ ¬ isLeftmostIn X H' m ∧
            ∀ i : Fin n, i ≠ m → (isLeftmostIn X H' i ↔ isLeftmostIn X H i) := by
          rcases lexLE_total X mu mv with hle | hle
          · refine ⟨mv, hmv_lm, ?_, ?_⟩
            · intro hmv'
              have hmv_mu : H'.Reachable mv mu :=
                (addEdge_reachable_iff H u v mv mu).mpr (Or.inr (Or.inr ⟨hmv_r.symm, hmu_r⟩))
              exact hmu_ne_mv (lexLE_antisymm X hle (hmv' mu hmv_mu))
            · intro i hi
              constructor
              · exact isLeftmostIn_anti X le_sup_left
              · intro hilm j hj
                rcases (addEdge_reachable_iff H u v i j).mp hj with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hilm j h1
                · have h_imu : i = mu := lexLE_antisymm X (hilm mu (h1.trans hmu_r)) (hmu_lm i (hmu_r.symm.trans h1.symm))
                  rw [h_imu]; exact lexLE_trans X hle (hmv_lm j (hmv_r.symm.trans h2))
                · have h_imv : i = mv := lexLE_antisymm X (hilm mv (h1.trans hmv_r)) (hmv_lm i (hmv_r.symm.trans h1.symm))
                  exact absurd h_imv hi
          · refine ⟨mu, hmu_lm, ?_, ?_⟩
            · intro hmu'
              have hmu_mv : H'.Reachable mu mv :=
                (addEdge_reachable_iff H u v mu mv).mpr (Or.inr (Or.inl ⟨hmu_r.symm, hmv_r⟩))
              exact hmu_ne_mv (lexLE_antisymm X (hmu' mv hmu_mv) hle)
            · intro i hi
              constructor
              · exact isLeftmostIn_anti X le_sup_left
              · intro hilm j hj
                rcases (addEdge_reachable_iff H u v i j).mp hj with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hilm j h1
                · have h_imu : i = mu := lexLE_antisymm X (hilm mu (h1.trans hmu_r)) (hmu_lm i (hmu_r.symm.trans h1.symm))
                  exact absurd h_imu hi
                · have h_imv : i = mv := lexLE_antisymm X (hilm mv (h1.trans hmv_r)) (hmv_lm i (hmv_r.symm.trans h1.symm))
                  rw [h_imv]; exact lexLE_trans X hle (hmu_lm j (hmu_r.symm.trans h2))
        rcases hex_drop with ⟨m, hm_H, hm_notH', hother⟩
        have hm_notD : m ∉ D := fun h => (hD m).mp h hm_H
        let D' := insert m D
        have hD' : ∀ i, i ∈ D' ↔ ¬ isLeftmostIn X H' i := fun i => by
          rw [Finset.mem_insert]
          by_cases him : i = m
          · subst him; simp [hm_notH']
          · simp [him, hD i, hother i him]
        have hcard' : Nat.card F'.edgeSet = D'.card := by
          rw [card_edgeSet_addEdge F (ne_of_lt huv) hF_notAdj, hcard, Finset.card_insert_of_notMem hm_notD]
        have htg_le : ∀ r : ℝ, 0 ≤ r → r < dist2 (X u) (X v) → isLeftmost X r m := fun r _ hr => by
          refine isLeftmostIn_anti X ?_ hm_H
          intro a b hab
          rcases lt_trichotomy a b with hlt_ab | rfl | hlt_ba
          · rcases hcov a b hlt_ab with hH | hmem
            · exact hH
            · exfalso
              have hge : dist2 (X u) (X v) ≤ dist2 (X a) (X b) := by
                rcases List.mem_cons.mp hmem with heq | hmem_r
                · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact le_rfl
                · exact hle_rest (a, b) hmem_r
              linarith [hab.2]
          · exact absurd rfl hab.1
          · rcases hcov b a hlt_ba with hH | hmem
            · exact hH.symm
            · exfalso
              have hge : dist2 (X u) (X v) ≤ dist2 (X b) (X a) := by
                rcases List.mem_cons.mp hmem with heq | hmem_r
                · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact le_rfl
                · exact hle_rest (b, a) hmem_r
              rw [dist2_symm (X b) (X a)] at hge
              linarith [hab.2]
        have hwt_step : dist2 (X u) (X v) ≤
            ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r m then (1 : ℝ) else 0) :=
          le_integral_leftmost_of_lt X m (dist2 (X u) (X v)) (dist2_nonneg _ _)
            (dist2_le_sqrt_two (hX u) (hX v)) htg_le
        have hwt' : treeWeight n X F' ≤
            ∑ i ∈ D', ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r i then (1 : ℝ) else 0) := by
          rw [treeWeight_addEdge X F huv hF_notAdj, Finset.sum_insert hm_notD]
          linarith
        exact ih F' H' D' hlt_rest hpw_rest hcov' hreach' hD' hcard' hwt'
  have hD0 : ∀ i : Fin n, i ∈ (∅ : Finset (Fin n)) ↔ ¬ isLeftmostIn X (⊥ : SimpleGraph (Fin n)) i := fun i => by
    simp only [Finset.notMem_empty, false_iff, not_not]
    intro j hj
    have heq : i = j := by
      rcases hj with ⟨w⟩
      cases w with
      | nil => rfl
      | cons h _ => exact False.elim h
    subst heq; exact lexLE_refl X i
  have hcard0 : Nat.card (⊥ : SimpleGraph (Fin n)).edgeSet = (∅ : Finset (Fin n)).card := by
    simp
  have hwt0 : treeWeight n X (⊥ : SimpleGraph (Fin n)) ≤
      ∑ i ∈ (∅ : Finset (Fin n)), ∫ r in (0 : ℝ)..Real.sqrt 2, (if isLeftmost X r i then (1 : ℝ) else 0) := by
    simp [treeWeight]
  rcases hKruskal sortedPairs ⊥ ⊥ ∅ hall_lt hsorted (fun u v huv => Or.inr (hmem_all u v huv))
      (fun _ _ => Iff.rfl) hD0 hcard0 hwt0 with ⟨F', hconn, hcard, hwt⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hTree : F'.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨hconn⟩, ?_⟩
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    exact hcard
  exact le_trans (mstLength_le_treeWeight X hTree) hwt


theorem card_isLeftmost_le_grid {n : ℕ} (X : Fin n → ℝ × ℝ)
    (hX : ∀ i, (X i).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (X i).2 ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r) :
    ((Finset.univ.filter fun i : Fin n => isLeftmost X r i).card : ℝ) ≤
      (Real.sqrt 2 / r + 1) ^ 2 := by
  classical
  let K : ℕ := Nat.floor (Real.sqrt 2 / r) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_gt : Real.sqrt 2 / r < (K : ℝ) := by
    simpa [K] using Nat.lt_floor_add_one (Real.sqrt 2 / r)
  have hK_le : (K : ℝ) ≤ Real.sqrt 2 / r + 1 := by
    have hfl : (Nat.floor (Real.sqrt 2 / r) : ℝ) ≤ Real.sqrt 2 / r :=
      Nat.floor_le (div_nonneg (Real.sqrt_nonneg 2) (le_of_lt hr))
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith
  have hinvK : (1 : ℝ) / (K : ℝ) < r / Real.sqrt 2 := by
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hK_rpos hs2_pos, one_mul, mul_comm]
    exact (div_lt_iff₀ hr).mp hK_gt
  let cellIdx (t : ℝ) : Fin K :=
    ⟨min (Nat.floor (t * (K : ℝ))) (K - 1), by omega⟩
  have hcell_close : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      cellIdx a = cellIdx b → |a - b| ≤ 1 / (K : ℝ) := by
    intro a b ha hb hEq
    have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hval : min (Nat.floor (a * K)) (K - 1) = min (Nat.floor (b * K)) (K - 1) := congrArg Fin.val hEq
    have hbox : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        ((min (Nat.floor (t * K)) (K - 1) : ℕ) : ℝ) ≤ t * K ∧
        t * K ≤ ((min (Nat.floor (t * K)) (K - 1) : ℕ) : ℝ) + 1 := fun t ht => by
      by_cases hlt : Nat.floor (t * K) ≤ K - 1
      · rw [Nat.min_eq_left hlt]
        exact ⟨Nat.floor_le (mul_nonneg ht.1 (le_of_lt hK_rpos)), le_of_lt (Nat.lt_floor_add_one _)⟩
      · rw [Nat.min_eq_right (by omega)]
        have hge : (K - 1 : ℕ) ≤ Nat.floor (t * K) := by omega
        have h1 : ((K - 1 : ℕ) : ℝ) ≤ (Nat.floor (t * K) : ℝ) := Nat.cast_le.mpr hge
        have h2 : (Nat.floor (t * K) : ℝ) ≤ t * K := Nat.floor_le (mul_nonneg ht.1 (le_of_lt hK_rpos))
        have h3 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
          rw [Nat.cast_sub hK_pos, Nat.cast_one]; ring
        exact ⟨le_trans h1 h2, by rw [h3]; nlinarith [ht.2]⟩
    have haB := hbox a ha
    have hbB := hbox b hb
    rw [hval] at haB
    rw [abs_le]
    have hdiff1 : -(1 : ℝ) ≤ (a - b) * K := by linarith [haB.1, hbB.2]
    have hdiff2 : (a - b) * K ≤ 1 := by linarith [haB.2, hbB.1]
    constructor
    · rw [← neg_div, div_le_iff₀ hK_rpos]; linarith
    · rw [le_div_iff₀ hK_rpos]; linarith
  let f : Fin n → Fin K × Fin K := fun i => (cellIdx (X i).1, cellIdx (X i).2)
  have hinj : Set.InjOn f (Finset.univ.filter fun i : Fin n => isLeftmost X r i) := by
    intro i hi j hj hfij
    have hi_lm : isLeftmost X r i := (Finset.mem_filter.mp hi).2
    have hj_lm : isLeftmost X r j := (Finset.mem_filter.mp hj).2
    have hx : |(X i).1 - (X j).1| ≤ 1 / (K : ℝ) :=
      hcell_close _ _ (hX i).1 (hX j).1 (congrArg Prod.fst hfij)
    have hy : |(X i).2 - (X j).2| ≤ 1 / (K : ℝ) :=
      hcell_close _ _ (hX i).2 (hX j).2 (congrArg Prod.snd hfij)
    have hdist : dist2 (X i) (X j) ≤ r := by
      unfold dist2
      have hsqx : ((X i).1 - (X j).1) ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hsqy : ((X i).2 - (X j).2) ^ 2 ≤ (1 / (K : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hstep : 2 * (1 / (K : ℝ)) ^ 2 ≤ r ^ 2 := by
        have h1 : (1 / (K : ℝ)) ^ 2 ≤ (r / Real.sqrt 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_of_lt hinvK) 2
        have h2 : 2 * (r / Real.sqrt 2) ^ 2 = r ^ 2 := by
          rw [div_pow, hs2_sq]; ring
        linarith
      calc Real.sqrt (((X i).1 - (X j).1) ^ 2 + ((X i).2 - (X j).2) ^ 2)
          ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = r := Real.sqrt_sq (le_of_lt hr)
    by_cases hij : i = j
    · exact hij
    · have hadj : (threshGraph X r).Adj i j := ⟨hij, hdist⟩
      exact lexLE_antisymm X (hi_lm j hadj.reachable) (hj_lm i hadj.symm.reachable)
  have hcard_le : (Finset.univ.filter fun i : Fin n => isLeftmost X r i).card ≤ K * K := by
    calc _ ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = K * K := by simp
  calc ((Finset.univ.filter fun i : Fin n => isLeftmost X r i).card : ℝ)
      ≤ ((K * K : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
    _ = (K : ℝ) ^ 2 := by push_cast; ring
    _ ≤ (Real.sqrt 2 / r + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2

end SMT2DUB
