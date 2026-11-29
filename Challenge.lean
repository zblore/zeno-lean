/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The quantum Zeno effect

P. Facchi and S. Pascazio, "Quantum Zeno dynamics: mathematical and physical aspects",
*J. Phys. A* 41 (2008) 493001, arXiv:0903.3297. If a projection `P` is measured `n` times during a
time `t`, and the system evolves under `U(s) = e^{−isH}` in between, then as `n → ∞`

  `(P U(t/n) P)ⁿ → e^{−it PHP} P`  (eqs. (27)–(33); Sec. 5, eqs. (76)–(81), for bounded `H`).

Inside the range of `P` the system evolves under `PHP`, and it does not leave that range. In the
rank-one case `P = ψψ†` this is the quantum Zeno effect: the probability `|⟨ψ, U(t/n) ψ⟩|^{2n}`
of finding the system in `ψ` at all `n` checks tends to `1` (eq. (8)).

This is the bounded case. The theorem of B. Misra and E. C. G. Sudarshan, *J. Math. Phys.* 18
(1977) 756, allows unbounded Hamiltonians and is not formalized here.

The statements:

* `zeno_limit`: in any complete normed algebra over `ℝ` with a unit of norm `1`, for any
  idempotent `P` and any `A`, `(P exp(A/n) P)ⁿ → exp(PAP) P`;
* `norm_zeno_sub_le`: when also `‖P‖ ≤ 1`, the bound
  `‖(P exp(A/n) P)ⁿ − exp(PAP) P‖ ≤ 2‖A‖² e^{‖A‖} / n` for `n ≥ 1` (the `O(1/n)` rate is known,
  and is not in Facchi–Pascazio);
* `zeno_dynamics`: for complex matrices, any matrix `H` and any idempotent `P`,
  `(P U(t/n) P)ⁿ → e^{−it PHP} P`, with `U(s) = evol H s = exp(−isH)` (eqs. (29)–(31)); the
  physical case is a Hermitian `H` and an orthogonal projection `P`;
* `tendsto_survival`: for an orthogonal projection `P`, a Hermitian `H` and a unit vector `ψ` in
  the range of `P`, the probability `‖(P U(t/n) P)ⁿ ψ‖²` that `ψ` is found in the range of `P` at
  all `n` measurements tends to `1`;
* `tendsto_survival_mixed` and `tendsto_zeno_state`: algebraic forms, for any matrix `ρ` with
  `PρP = ρ` and `tr ρ = 1`, positive or not: the trace `tr(Vₙ ρ Vₙᴴ)`, `Vₙ = (P U(t/n) P)ⁿ`,
  tends to `1` (eqs. (28), (33)), and `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to `U_Z(t) ρ U_Z(t)ᴴ` with
  `U_Z(t) = e^{−it PHP}` (eqs. (27), (32)). Without positivity the trace is not a probability;
* `tendsto_survival_density` and `tendsto_zeno_state_density`: the physical statements, for a
  density matrix `ρ` (positive semidefinite, with `PρP = ρ` and `tr ρ = 1`): the survival
  probability `tr(Vₙ ρ Vₙᴴ)` is a real number in `[0, 1]` for every `n` and tends to `1`; each
  `Vₙ ρ Vₙᴴ` is positive semidefinite, the limit `U_Z(t) ρ U_Z(t)ᴴ` is a density matrix, and
  `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to it. That quotient is the state after the measurements when
  its trace is positive, as for all large `n`; at trace `0`, Lean's `0⁻¹ = 0` makes it `0`;
* `quantum_zeno`: for a Hermitian `H` and a unit vector `ψ`, `|⟨ψ, U(t/n) ψ⟩|^{2n} → 1`;
* `norm_zeno_operator_sub_le` and `tendsto_zeno_operator`: for a bounded `H` and an orthogonal
  projection `P` on a nonzero complex Hilbert space `E`, `(P e^{−i(t/n)H} P)ⁿ → e^{−it PHP} P` in
  operator norm, with the bound `2 (|t| ‖H‖)² e^{|t| ‖H‖} / n` (Section 5).

Vectors are functions `ι → ℂ` on a finite type, `‖ψ‖² = ∑ᵢ ‖ψᵢ‖²` is written out, and
`⟨ψ, v⟩ = star ψ ⬝ᵥ v`. For a complex number `z`, `0 ≤ z` and `z ≤ 1` are Mathlib's
`ComplexOrder`: `z` is real and in that range. Matrices carry Mathlib's usual (entrywise)
topology; no matrix norm appears in the statements. The definition is that of
`Zeno/Defs.lean`, verbatim.
-/

@[expose] public section

open NormedSpace

namespace Zeno

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `U(s) = e^{−isH}` for a matrix `H` and a time `s`. For a Hermitian `H` (a Hamiltonian) it is
the unitary time evolution. -/
noncomputable def evol (H : Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  exp ((-(s : ℂ) * Complex.I) • H)

end Zeno

open NormedSpace Filter Topology Matrix
open scoped ComplexOrder

namespace Zeno

section Banach

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

/-- **The Zeno product formula.** For any idempotent `P` and any `A`,
`(P exp(A/n) P)ⁿ → exp(PAP) P`. -/
theorem zeno_limit (P A : 𝔸) (hP : IsIdempotentElem P) :
    Tendsto (fun n : ℕ => (P * exp ((n : ℝ)⁻¹ • A) * P) ^ n) atTop
      (𝓝 (exp (P * A * P) * P)) := by
  sorry

/-- **The explicit rate**, when `‖P‖ ≤ 1` (for example an orthogonal projection in a
C*-algebra): `‖(P exp(A/n) P)ⁿ − exp(PAP) P‖ ≤ 2‖A‖² e^{‖A‖} / n` for `n ≥ 1`. -/
theorem norm_zeno_sub_le (P A : 𝔸) (hP : IsIdempotentElem P) (hP1 : ‖P‖ ≤ 1) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖(P * exp ((n : ℝ)⁻¹ • A) * P) ^ n - exp (P * A * P) * P‖
      ≤ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖ / n := by
  sorry

end Banach

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Quantum Zeno dynamics** (Facchi–Pascazio eqs. (29)–(31)), as a product formula: for any
idempotent matrix `P` and any matrix `H`, `(P U(t/n) P)ⁿ → e^{−it PHP} P`. The physical case is
a Hermitian `H` and an orthogonal projection `P`. -/
theorem zeno_dynamics (P H : Matrix ι ι ℂ) (hP : IsIdempotentElem P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * evol H (t / n) * P) ^ n) atTop (𝓝 (evol (P * H * P) t * P)) := by
  sorry

/-- **Survival in the measured subspace** (Facchi–Pascazio eqs. (27)–(33)): a unit vector `ψ` in
the range of an orthogonal projection `P` is found in the range of `P` at all `n` measurements
during a time `t` with probability `‖(P U(t/n) P)ⁿ ψ‖²`, and this tends to `1`. -/
theorem tendsto_survival (P H : Matrix ι ι ℂ) (hP : P.IsHermitian) (hPP : IsIdempotentElem P)
    (hH : H.IsHermitian) (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (hPψ : P *ᵥ ψ = ψ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ i, ‖((P * evol H (t / n) * P) ^ n *ᵥ ψ) i‖ ^ 2) atTop (𝓝 1) := by
  sorry

/-- **The survival trace, algebraic form** (Facchi–Pascazio eqs. (28) and (33)): for any matrix
`ρ` with `PρP = ρ` and `tr ρ = 1`, the trace `tr(Vₙ ρ Vₙᴴ)`, `Vₙ = (P U(t/n) P)ⁿ`, tends to
`tr(ρP) = 1`. No positivity is assumed, and without it the trace is not a probability: for
`ρ = diag(2, −1, 0)` it can be `−1`. For a density matrix it is the survival probability; see
`tendsto_survival_density`. -/
theorem tendsto_survival_mixed (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ)
    (htr : ρ.trace = 1) (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace)
      atTop (𝓝 1) := by
  sorry

/-- **The normalized limit, algebraic form** (Facchi–Pascazio eqs. (27) and (32)): for any matrix
`ρ` with `PρP = ρ` and `tr ρ = 1`, `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to `U_Z(t) ρ U_Z(t)ᴴ` with
`U_Z(t) = e^{−it PHP}`. Without positivity these matrices need not be states. For a density
matrix the quotient is the state after the `n` measurements whenever its trace is positive,
which holds for all large `n`; see `tendsto_zeno_state_density`. -/
theorem tendsto_zeno_state (P H : Matrix ι ι ℂ) (hP : P.IsHermitian) (hPP : IsIdempotentElem P)
    (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace⁻¹ •
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ))
      atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ)) := by
  sorry

/-- **Survival for a density matrix** (Facchi–Pascazio eqs. (28) and (33)): for a density matrix
`ρ` supported in the range of an orthogonal projection `P`, the probability `tr(Vₙ ρ Vₙᴴ)` of
finding the system in the range of `P` at all `n` measurements is a real number in `[0, 1]`, and
it tends to `1`. -/
theorem tendsto_survival_density (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ0 : ρ.PosSemidef)
    (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    (∀ n : ℕ, 0 ≤ ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace ∧
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace ≤ 1) ∧
      Tendsto (fun n : ℕ =>
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace)
        atTop (𝓝 1) := by
  sorry

/-- **The state after Zeno dynamics, for a density matrix** (Facchi–Pascazio eqs. (27) and (32)):
for a density matrix `ρ` supported in the range of an orthogonal projection `P`, each
unnormalized state `Vₙ ρ Vₙᴴ` is positive semidefinite, the limit `U_Z(t) ρ U_Z(t)ᴴ`,
`U_Z(t) = e^{−it PHP}`, is a density matrix, and `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to it. That
quotient is the state after the `n` measurements when its trace is positive, as it is for all
large `n`. When the trace is `0` the outcome has probability `0` and there is no state after it;
Lean's convention `0⁻¹ = 0` then makes the quotient `0`. -/
theorem tendsto_zeno_state_density (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ0 : ρ.PosSemidef)
    (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    (∀ n : ℕ, ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).PosSemidef) ∧
      (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).PosSemidef ∧
      (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).trace = 1 ∧
      Tendsto (fun n : ℕ =>
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace⁻¹ •
            ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ))
        atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ)) := by
  sorry

/-- **The quantum Zeno effect** (Facchi–Pascazio eq. (8)): the probability that a system
prepared in the unit vector `ψ`, checked `n` times during a time `t`, is found in `ψ` at every
check is `|⟨ψ, U(t/n) ψ⟩|^{2n}`, and this tends to `1`. -/
theorem quantum_zeno (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ψ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖star ψ ⬝ᵥ (evol H (t / n) *ᵥ ψ)‖ ^ (2 * n)) atTop (𝓝 1) := by
  sorry

section Operator

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Nontrivial E]

/-- **Zeno dynamics for a bounded generator, with a rate** (Facchi–Pascazio Section 5, where `H`
is a bounded self-adjoint Hamiltonian): for an orthogonal projection `P` and any bounded `H` on a
nonzero complex Hilbert space,
`‖(P e^{−i(t/n)H} P)ⁿ − e^{−it PHP} P‖ ≤ 2 (|t| ‖H‖)² e^{|t| ‖H‖} / n` for `n ≥ 1`. -/
theorem norm_zeno_operator_sub_le (P H : E →L[ℂ] E) (hP : IsStarProjection P) (t : ℝ) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖(P * exp ((-((t / n : ℝ) : ℂ) * Complex.I) • H) * P) ^ n
        - exp ((-(t : ℂ) * Complex.I) • (P * H * P)) * P‖
      ≤ 2 * (|t| * ‖H‖) ^ 2 * Real.exp (|t| * ‖H‖) / n := by
  sorry

/-- **Zeno dynamics for a bounded generator** (Facchi–Pascazio Section 5, eq. (81), where `H` is
self-adjoint): for an orthogonal projection `P` and any bounded `H`,
`(P e^{−i(t/n)H} P)ⁿ → e^{−it PHP} P`. -/
theorem tendsto_zeno_operator (P H : E →L[ℂ] E) (hP : IsStarProjection P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * exp ((-((t / n : ℝ) : ℂ) * Complex.I) • H) * P) ^ n) atTop
      (𝓝 (exp ((-(t : ℂ) * Complex.I) • (P * H * P)) * P)) := by
  sorry

end Operator

end Zeno
