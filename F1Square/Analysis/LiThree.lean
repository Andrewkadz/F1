/-
F1 square — the **three-slice realization of the `Li.LiDecomposition` interface**, extending the
two-slice realization (`LiTwo.lean`) to `n = 3` now that the third Li coefficient exists.

The Bombieri–Lagarias split `λₙ = λₙ^{arith} + λₙ^{∞}` was realized at `n = 1, 2` by
`li_decomposition_two_realized` (`LiTwo.lean`). The `n = 3` slice was previously the trivial
fallback because it needs the second Stieltjes constant `γ₂`. That input is now BUILT: `Rgamma2`
(v0.20.0) gives the third η-anchor `η₂ = −γ³ − 3γγ₁ − (3/2)γ₂` (`Reta2`), hence the closed-form
arithmetic part `λ₃^{arith} = −(3η₀ + 3η₁ + η₂)` (`Rlambda3_arith`) and the third Li coefficient
`λ₃ = λ₃^{arith} + genuineArchSeq 3` (`Rlambda3`, `LambdaThree.lean`). Because `Rlambda3` is DEFINED
as that sum, the `n = 3` decomposition `Rlambda3_decomposition` is definitional — the split is the
definition, exactly as it is classically.

This file assembles the three genuine slices into a single Li sequence (`liLamSeqThree`) with its
arithmetic/archimedean pieces (`liArithSeqThree` / `liArchSeqThree`) and realizes
`Li.LiDecomposition` at all three (`li_decomposition_three_realized`). All three slices are
certified positive (`liThree_evidence`, now that `Rlambda3_pos` is proved) — the deepest
realization of the interface to date, and evidence for Li's criterion at `n = 1, 2, 3`.

HONEST SCOPE: `n = 1, 2, 3` are genuine; for `n ≥ 4` the sequences fall back to the trivial split
(the higher η_j need `γ₃, …`). Nothing here bears on `λₙ > 0 ∀ n` — that is RH and stays OPEN.

Pure Lean 4 core, no Mathlib, no `sorry`, choice-free; audited by `scripts/honesty_audit.sh`.
-/

import F1Square.Analysis.LiTwo
import F1Square.Analysis.LambdaThree
import F1Square.Analysis.LambdaThreePos

namespace UOR.Bridge.F1Square.Analysis

/-- **The archimedean part of `λ₃`**: `λ₃^{∞} = genuineArchSeq 3` (the Gamma-factor place; the
    general `ζ(j)`-binomial construction, needing `ζ(2), ζ(3)`). Named for parallelism with
    `Rlambda1_arch` / `Rlambda2_arch`. -/
def Rlambda3_arch : Real := genuineArchSeq 3

/-- **The Bombieri–Lagarias decomposition of `λ₃`**: `λ₃ = λ₃^{arith} + λ₃^{∞}` — the genuine
    three-place split of the third Li coefficient (the `n = 3` companion of
    `Rlambda2_decomposition`). Definitional: `Rlambda3` IS `Radd Rlambda3_arith (genuineArchSeq 3)`. -/
theorem Rlambda3_decomposition : Req Rlambda3 (Radd Rlambda3_arith Rlambda3_arch) := by
  unfold Rlambda3 Rlambda3_arch
  exact Req_refl _

-- ===========================================================================
-- The three-slice realization of `Li.LiDecomposition`.
-- ===========================================================================

/-- The arithmetic sequence with all three genuine slices: `λ₁^{arith} = γ`,
    `λ₂^{arith} = 2γ − (γ² + 2γ₁)`, `λ₃^{arith} = −(3η₀ + 3η₁ + η₂)`, `0` elsewhere (the higher
    slices need the higher Stieltjes constants `γ₃, …`). -/
def liArithSeqThree : Nat → Real := fun n =>
  if n = 1 then Rlambda1_arith
  else if n = 2 then Rlambda2_arith
  else if n = 3 then Rlambda3_arith else zero

/-- The archimedean sequence with all three genuine slices. -/
def liArchSeqThree : Nat → Real := fun n =>
  if n = 1 then Rlambda1_arch
  else if n = 2 then Rlambda2_arch
  else if n = 3 then Rlambda3_arch else zero

/-- The Li sequence with all three genuine values: `λ₁`, `λ₂`, `λ₃` at `n = 1, 2, 3`,
    `arith + arch` elsewhere. -/
def liLamSeqThree : Nat → Real := fun n =>
  if n = 1 then Rlambda1
  else if n = 2 then Rlambda2
  else if n = 3 then Rlambda3
  else Radd (liArithSeqThree n) (liArchSeqThree n)

/-- **`Li.LiDecomposition`, realized with THREE genuine slices**: the split
    `λₙ = λₙ^{arith} + λₙ^{∞}` holds for `liLamSeqThree`, and at `n = 1, 2, 3` its pieces are the
    genuine Bombieri–Lagarias arithmetic/archimedean parts (`Rlambda1_decomposition`,
    `Rlambda2_decomposition`, `Rlambda3_decomposition`) — the deepest realization of the interface
    to date, extending `li_decomposition_two_realized`. -/
theorem li_decomposition_three_realized :
    Li.LiDecomposition liLamSeqThree liArithSeqThree liArchSeqThree := by
  intro n
  by_cases h1 : n = 1
  · subst h1
    simp only [liLamSeqThree, liArithSeqThree, liArchSeqThree, if_pos rfl]
    exact Rlambda1_decomposition
  · by_cases h2 : n = 2
    · subst h2
      simp only [liLamSeqThree, liArithSeqThree, liArchSeqThree, if_neg h1, if_pos rfl]
      exact Rlambda2_decomposition
    · by_cases h3 : n = 3
      · subst h3
        simp only [liLamSeqThree, liArithSeqThree, liArchSeqThree, if_neg h1, if_neg h2, if_pos rfl]
        exact Rlambda3_decomposition
      · simp only [liLamSeqThree, liArithSeqThree, liArchSeqThree, if_neg h1, if_neg h2, if_neg h3]
        exact Req_refl _

/-- **The three-slice positivity evidence**: all three genuine slices of the realized Li sequence
    are certified positive (`Rlambda1_pos`, `Rlambda2_pos`, `Rlambda3_pos`; true values
    `λ₁ ≈ 0.0230957`, `λ₂ ≈ 0.0923457`, `λ₃ ≈ 0.2076389`) — evidence for Li's criterion at
    `n = 1, 2, 3`, NOT the crux (`λₙ > 0 ∀ n` = RH stays open). -/
theorem liThree_evidence :
    Pos (liLamSeqThree 1) ∧ Pos (liLamSeqThree 2) ∧ Pos (liLamSeqThree 3) :=
  ⟨Rlambda1_pos, Rlambda2_pos, Rlambda3_pos⟩

end UOR.Bridge.F1Square.Analysis
