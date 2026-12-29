module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Random Euclidean Steiner Tree Constant ($C_{112a}$): Upper Bound Challenge

Defines the planar random Euclidean Steiner minimal tree constant $C_{112a}$ directly from
finite i.i.d. uniform point sets $X_1, \dots, X_n \in [0, 1]^2$:
$$C_{112a} = \limsup_{n \to \infty} \frac{\mathbb{E}[L_{\mathrm{SMT}}(X_1, \dots, X_n)]}{\sqrt{n}},$$
where $L_{\mathrm{SMT}}(X_1, \dots, X_n)$ is the infimum of Euclidean spanning tree lengths
over all finite sets of Steiner points $S_1, \dots, S_m \in \mathbb{R}^2$.

Certifies the rational upper bound:
$$C_{112a} \le \frac{6987}{10000} = 0.6987.$$
-/

@[expose] public section

namespace SMT2DUB

open Finset BigOperators MeasureTheory

/-- Euclidean distance between two points in `ℝ × ℝ`. -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Total Euclidean edge length of a graph `T` on `Fin n` with vertex positions `X`. -/
noncomputable def treeWeight (n : ℕ) (X : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decRel T.Adj
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    if T.Adj p.1 p.2 then dist2 (X p.1) (X p.2) else 0

/-- Concatenation of `n` terminal points `X` and `m` Steiner points `S`. -/
def joinPts {n m : ℕ} (X : Fin n → ℝ × ℝ) (S : Fin m → ℝ × ℝ) : Fin (n + m) → ℝ × ℝ :=
  fun k => if h : k.1 < n then X ⟨k.1, h⟩ else S ⟨k.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.2⟩

/-- Minimum Euclidean Steiner tree length on `n` points `X : Fin n → ℝ × ℝ`. -/
noncomputable def smtLength (n : ℕ) (X : Fin n → ℝ × ℝ) : ℝ :=
  sInf {w : ℝ | ∃ (m : ℕ) (S : Fin m → ℝ × ℝ) (T : SimpleGraph (Fin (n + m))),
    T.IsTree ∧ w = treeWeight (n + m) (joinPts X S) T}

/-- Uniform Lebesgue probability measure on the unit square `[0, 1] × [0, 1]`. -/
noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Product probability measure for `n` i.i.d. uniform points in `[0, 1]^2`. -/
noncomputable def configMeasure (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => unitSquareMeasure

/-- The planar random Euclidean Steiner tree constant `C_112a`:
    `lim sup_{n → ∞} E[L_SMT(X_1, ..., X_n)] / √n`. -/
noncomputable def smtConst2D : ℝ :=
  Filter.limsup (fun n : ℕ => (∫ X, smtLength n X ∂configMeasure n) / Real.sqrt (n : ℝ)) Filter.atTop

/-- Main certified rational upper bound on `C_112a = smtConst2D`:
    `C_112a ≤ 6987 / 10000`. -/
theorem c112a_le_bound :
    smtConst2D ≤ (6987 : ℝ) / 10000 := by
  sorry

end SMT2DUB
