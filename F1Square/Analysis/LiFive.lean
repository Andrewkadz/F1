/-
F1 square — the **five-slice realization of the `Li.LiDecomposition` interface**, extending the
three-slice realization (`LiThree.lean`) to `n = 4, 5` now that the fourth and fifth Li
coefficients exist.

The Bombieri–Lagarias split `λₙ = λₙ^{arith} + λₙ^{∞}` was realized at `n = 1, 2, 3` by
`li_decomposition_three_realized` (`LiThree.lean`). The `n = 4, 5` slices need the higher Stieltjes
constants `γ₃` (`η₃`, `LambdaFour.lean`) and `γ₄` (`η₄`, `LambdaFive.lean`), both now BUILT: they
give the closed-form arithmetic parts `Rlambda4_arith`/`Rlambda5_arith` and hence the coefficients
`Rlambda4 = Rlambda4_arith + genuineArchSeq 4`, `Rlambda5 = Rlambda5_arith + genuineArchSeq 5`.
Because each `Rlambdaₙ` is DEFINED as that sum, the `n = 4, 5` decompositions are definitional —
the split is the definition, exactly as it is classically. Both slices are certified positive
(`Rlambda4_pos`, `Rlambda5_pos`), so the assembled realization carries positivity evidence at
`n = 1, …, 5`.

HONEST SCOPE: `n = 1, …, 5` are genuine; for `n ≥ 6` the sequences fall back to the trivial split
(the higher η_j need `γ₅, …`). Nothing here bears on `λₙ > 0 ∀ n` — that is RH and stays OPEN.

Pure Lean 4 core, no Mathlib, no `sorry`, choice-free; audited by `scripts/honesty_audit.sh`.
-/

import F1Square.Analysis.LiThree
import F1Square.Analysis.LambdaFour
import F1Square.Analysis.LambdaFourPos
import F1Square.Analysis.LambdaFive
import F1Square.Analysis.LambdaFivePos

namespace UOR.Bridge.F1Square.Analysis

/-- **The archimedean part of `λ₄`**: `λ₄^{∞} = genuineArchSeq 4` (the Gamma-factor place). -/
def Rlambda4_arch : Real := genuineArchSeq 4

/-- **The archimedean part of `λ₅`**: `λ₅^{∞} = genuineArchSeq 5` (the Gamma-factor place). -/
def Rlambda5_arch : Real := genuineArchSeq 5

/-- **The Bombieri–Lagarias decomposition of `λ₄`**: `λ₄ = λ₄^{arith} + λ₄^{∞}`. Definitional:
    `Rlambda4` IS `Radd Rlambda4_arith (genuineArchSeq 4)`. -/
theorem Rlambda4_decomposition : Req Rlambda4 (Radd Rlambda4_arith Rlambda4_arch) := by
  unfold Rlambda4 Rlambda4_arch
  exact Req_refl _

/-- **The Bombieri–Lagarias decomposition of `λ₅`**: `λ₅ = λ₅^{arith} + λ₅^{∞}`. Definitional:
    `Rlambda5` IS `Radd Rlambda5_arith (genuineArchSeq 5)`. -/
theorem Rlambda5_decomposition : Req Rlambda5 (Radd Rlambda5_arith Rlambda5_arch) := by
  unfold Rlambda5 Rlambda5_arch
  exact Req_refl _

-- ===========================================================================
-- The five-slice realization of `Li.LiDecomposition`.
-- ===========================================================================

/-- The arithmetic sequence with all five genuine slices, `0` beyond (the higher slices need the
    higher Stieltjes constants `γ₅, …`). -/
def liArithSeqFive : Nat → Real := fun n =>
  if n = 1 then Rlambda1_arith
  else if n = 2 then Rlambda2_arith
  else if n = 3 then Rlambda3_arith
  else if n = 4 then Rlambda4_arith
  else if n = 5 then Rlambda5_arith else zero

/-- The archimedean sequence with all five genuine slices. -/
def liArchSeqFive : Nat → Real := fun n =>
  if n = 1 then Rlambda1_arch
  else if n = 2 then Rlambda2_arch
  else if n = 3 then Rlambda3_arch
  else if n = 4 then Rlambda4_arch
  else if n = 5 then Rlambda5_arch else zero

/-- The Li sequence with all five genuine values: `λ₁, …, λ₅` at `n = 1, …, 5`,
    `arith + arch` elsewhere. -/
def liLamSeqFive : Nat → Real := fun n =>
  if n = 1 then Rlambda1
  else if n = 2 then Rlambda2
  else if n = 3 then Rlambda3
  else if n = 4 then Rlambda4
  else if n = 5 then Rlambda5
  else Radd (liArithSeqFive n) (liArchSeqFive n)

/-- **`Li.LiDecomposition`, realized with FIVE genuine slices**: the split
    `λₙ = λₙ^{arith} + λₙ^{∞}` holds for `liLamSeqFive`, and at `n = 1, …, 5` its pieces are the
    genuine Bombieri–Lagarias arithmetic/archimedean parts (`Rlambda{1..5}_decomposition`) — the
    deepest realization of the interface to date, extending `li_decomposition_three_realized`. -/
theorem li_decomposition_five_realized :
    Li.LiDecomposition liLamSeqFive liArithSeqFive liArchSeqFive := by
  intro n
  by_cases h1 : n = 1
  · subst h1
    simp only [liLamSeqFive, liArithSeqFive, liArchSeqFive, if_pos rfl]
    exact Rlambda1_decomposition
  · by_cases h2 : n = 2
    · subst h2
      simp only [liLamSeqFive, liArithSeqFive, liArchSeqFive, if_neg h1, if_pos rfl]
      exact Rlambda2_decomposition
    · by_cases h3 : n = 3
      · subst h3
        simp only [liLamSeqFive, liArithSeqFive, liArchSeqFive, if_neg h1, if_neg h2, if_pos rfl]
        exact Rlambda3_decomposition
      · by_cases h4 : n = 4
        · subst h4
          simp only [liLamSeqFive, liArithSeqFive, liArchSeqFive,
            if_neg h1, if_neg h2, if_neg h3, if_pos rfl]
          exact Rlambda4_decomposition
        · by_cases h5 : n = 5
          · subst h5
            simp only [liLamSeqFive, liArithSeqFive, liArchSeqFive,
              if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos rfl]
            exact Rlambda5_decomposition
          · simp only [liLamSeqFive, liArithSeqFive, liArchSeqFive,
              if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            exact Req_refl _

/-- **The five-slice positivity evidence**: all five genuine slices of the realized Li sequence are
    certified positive (`Rlambda{1..5}_pos`; true values `λ₁ ≈ 0.0230957`, `λ₂ ≈ 0.0923457`,
    `λ₃ ≈ 0.2076389`, `λ₄ ≈ 0.3687904`, `λ₅ ≈ 0.5755110`) — evidence for Li's criterion at
    `n = 1, …, 5`, NOT the crux (`λₙ > 0 ∀ n` = RH stays open). -/
theorem liFive_evidence :
    Pos (liLamSeqFive 1) ∧ Pos (liLamSeqFive 2) ∧ Pos (liLamSeqFive 3)
    ∧ Pos (liLamSeqFive 4) ∧ Pos (liLamSeqFive 5) :=
  ⟨Rlambda1_pos, Rlambda2_pos, Rlambda3_pos, Rlambda4_pos, Rlambda5_pos⟩

end UOR.Bridge.F1Square.Analysis
