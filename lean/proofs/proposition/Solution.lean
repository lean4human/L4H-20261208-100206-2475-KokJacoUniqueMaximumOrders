-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet

open D5.S0.Certificates.JacoExponentialDominationRefutation
open D5.S3.ConceptDynamics.GraphColoring.JacoDomPathDiameterRefutation
open D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet

private theorem endpointTable_eq (i : ℕ) :
    KokJacoConjecture24.endpointTable i = endpointTable i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [KokJacoConjecture24.endpointTable, endpointTable, ih]
    rfl

private theorem graph_eq (n : ℕ) : KokJacoConjecture24.graph n = jaco n := by
  ext u v
  change ((u.1 < v.1 ∧ v.1 ≤ KokJacoConjecture24.rightEndpoint u.1) ∨
    (v.1 < u.1 ∧ u.1 ≤ KokJacoConjecture24.rightEndpoint v.1)) ↔ Adj u.1 v.1
  simp only [KokJacoConjecture24.rightEndpoint, endpointTable_eq, Adj, jacoRight]

private theorem maximumLabels_congr {n : ℕ} (G H : SimpleGraph (Vertex n))
    [instG : DecidableRel G.Adj] [instH : DecidableRel H.Adj] (h : G = H) :
    (Finset.univ.filter fun v => G.degree v = G.maxDegree).map
      (Function.Embedding.subtype _) =
    (Finset.univ.filter fun v => H.degree v = H.maxDegree).map
      (Function.Embedding.subtype _) := by
  subst H
  cases Subsingleton.elim instH instG
  rfl

private theorem maximumLabels_eq (n : ℕ) :
    KokJacoConjecture24.maximumLabels n = jaconian n := by
  unfold KokJacoConjecture24.maximumLabels jaconian
  exact maximumLabels_congr _ _ (graph_eq n)

private theorem a035336_three : KokJacoConjecture24.a035336 3 = 10 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hnonneg := Real.sqrt_nonneg 5
  have hlo : (5 : ℝ) / 3 ≤ Real.sqrt 5 := by nlinarith
  have hhi : Real.sqrt 5 < (7 : ℝ) / 3 := by nlinarith
  have hfloor : ⌊(3 : ℝ) * Real.goldenRatio⌋₊ = 4 := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor <;> simp only [Real.goldenRatio, Nat.cast_ofNat] <;> linarith
  change 2 * ⌊(3 : ℝ) * Real.goldenRatio⌋₊ + (3 - 1) = 10
  rw [hfloor]

private theorem maximumLabels_ten :
    KokJacoConjecture24.maximumLabels 10 = {6, 7} := by
  rw [maximumLabels_eq, (D5.S3.ConceptDynamics.GraphColoring.JacoMaximumSet.result.2.1 10
    (by decide)).2.1]
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  have singleton := (conjecture 10 (by decide)).mpr ⟨3, le_rfl, a035336_three.symm⟩
  rw [maximumLabels_ten] at singleton
  simp at singleton
