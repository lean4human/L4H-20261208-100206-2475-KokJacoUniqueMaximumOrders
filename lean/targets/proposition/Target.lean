import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.NumberTheory.Real.GoldenRatio

/-- Extend the right-endpoint table of the linear Jaco construction by one vertex. -/
def KokJacoConjecture24.extendEndpoints (table : Array ℕ) (i : ℕ) : Array ℕ :=
  let earlierNeighbors := ((Finset.range i).filter fun j => 1 ≤ j ∧ i ≤ table[j]!).card
  table.push (2 * i - earlierNeighbors)

/-- Index 0 is a dummy entry. Each positive index is a vertex label. -/
def KokJacoConjecture24.endpointTable : ℕ → Array ℕ
  | 0 => [0].toArray
  | i + 1 => extendEndpoints (endpointTable i) (i + 1)

/-- The last possible higher neighbor of vertex `i` before truncation. -/
def KokJacoConjecture24.rightEndpoint (i : ℕ) : ℕ :=
  (endpointTable i).back!

abbrev KokJacoConjecture24.Vertex (n : ℕ) := ↑(Finset.Icc 1 n)

/-- The undirected underlying graph on the labels from 1 through `n`. -/
def KokJacoConjecture24.graph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v :=
    (u.1 < v.1 ∧ v.1 ≤ rightEndpoint u.1) ∨ (v.1 < u.1 ∧ u.1 ≤ rightEndpoint v.1)
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩

instance (n : ℕ) : DecidableRel (KokJacoConjecture24.graph n).Adj := by
  intro u v
  unfold KokJacoConjecture24.graph
  infer_instance

/-- The labels of all vertices whose ordinary degree is maximal. -/
def KokJacoConjecture24.maximumLabels (n : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun v : Vertex n => (graph n).degree v = (graph n).maxDegree).map
    (Function.Embedding.subtype _)

/-- The OEIS A035336 formula, with the conjecture using only `t ≥ 3`. -/
noncomputable def KokJacoConjecture24.a035336 (t : ℕ) : ℕ :=
  2 * ⌊(t : ℝ) * Real.goldenRatio⌋₊ + (t - 1)

/-- Kok's Conjecture 2.4 as printed in arXiv:2507.16500v1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((KokJacoConjecture24.maximumLabels n).card = 1 ↔
      ∃ t : ℕ, 3 ≤ t ∧ n = KokJacoConjecture24.a035336 t)
