# The quantum Zeno effect, in Lean

**Theorem** (quantum Zeno dynamics, bounded case; P. Facchi and S. Pascazio, "Quantum Zeno dynamics: mathematical and physical aspects", *J. Phys. A* 41 (2008) 493001, eqs. (27)–(33) and Section 5, eqs. (76)–(81)). If a projection `P` is measured `n` times during a time `t`, and the system evolves under `U(s) = e^{−isH}` in between, then

  `(P U(t/n) P)ⁿ → e^{−it PHP} P`  as `n → ∞`.

As the number of measurements in a fixed time grows, the probability that a quantum system is found in the measured subspace every time tends to `1`; in the limit of continuous measurement it never leaves. (The convergence need not be monotone: for a qubit with `H = σx` at `t = π`, one check finds it back in `|0⟩` with certainty, two checks never.) Inside the subspace the system still evolves, under the projected Hamiltonian `PHP`. In the rank-one case `P = ψψ†` this is the quantum Zeno effect, "a watched pot never boils": the probability `|⟨ψ, U(t/n) ψ⟩|^{2n}` of finding the system in `ψ` at every one of `n` checks tends to `1` (eq. (8)).

This repository proves it in Lean 4 with Mathlib:

- as a product formula in any complete normed algebra with a unit of norm `1`, for any idempotent `P`, with an explicit `O(1/n)` bound when `‖P‖ ≤ 1`;
- for any bounded operator `H` on a nonzero complex Hilbert space, which includes the bounded self-adjoint Hamiltonians of Facchi and Pascazio's Section 5;
- for finite-dimensional systems with selective projective measurements, in the forms of Section 3, eqs. (27)–(33): the Zeno dynamics, the survival probability for pure states and for density matrices, and the state after the measurements; and the quantum Zeno effect itself, eq. (8). The mixed-state limits are also proved as plain trace statements for any matrix `ρ` with `PρP = ρ` and `tr ρ = 1`, without positivity; those make no claim about probabilities.

This is the bounded case. The theorem of B. Misra and E. C. G. Sudarshan ("The Zeno's paradox in quantum theory", *J. Math. Phys.* 18 (1977) 756–763) allows unbounded Hamiltonians, and it assumes that the limit exists (Facchi–Pascazio, Section 10). It is not formalized here.

## The statements

```lean
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

theorem Zeno.zeno_limit (P A : 𝔸) (hP : IsIdempotentElem P) :
    Tendsto (fun n : ℕ => (P * exp ((n : ℝ)⁻¹ • A) * P) ^ n) atTop
      (𝓝 (exp (P * A * P) * P))

theorem Zeno.norm_zeno_sub_le (P A : 𝔸) (hP : IsIdempotentElem P) (hP1 : ‖P‖ ≤ 1) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖(P * exp ((n : ℝ)⁻¹ • A) * P) ^ n - exp (P * A * P) * P‖
      ≤ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖ / n
```

For bounded operators on a nonzero complex Hilbert space `E`, with `P` an orthogonal projection (`IsStarProjection P`) and `H` any bounded operator:

```lean
theorem Zeno.norm_zeno_operator_sub_le (P H : E →L[ℂ] E) (hP : IsStarProjection P) (t : ℝ)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(P * exp ((-((t / n : ℝ) : ℂ) * Complex.I) • H) * P) ^ n
        - exp ((-(t : ℂ) * Complex.I) • (P * H * P)) * P‖
      ≤ 2 * (|t| * ‖H‖) ^ 2 * Real.exp (|t| * ‖H‖) / n

theorem Zeno.tendsto_zeno_operator (P H : E →L[ℂ] E) (hP : IsStarProjection P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * exp ((-((t / n : ℝ) : ℂ) * Complex.I) • H) * P) ^ n) atTop
      (𝓝 (exp ((-(t : ℂ) * Complex.I) • (P * H * P)) * P))
```

For a finite-dimensional system, with a basis indexed by a finite type `ι`, `evol H s = exp((−is) • H)` is `U(s) = e^{−isH}`, and `Vₙ = (P U(t/n) P)ⁿ`:

```lean
theorem Zeno.zeno_dynamics (P H : Matrix ι ι ℂ) (hP : IsIdempotentElem P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * evol H (t / n) * P) ^ n) atTop (𝓝 (evol (P * H * P) t * P))

theorem Zeno.tendsto_survival (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hPψ : P *ᵥ ψ = ψ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ i, ‖((P * evol H (t / n) * P) ^ n *ᵥ ψ) i‖ ^ 2) atTop (𝓝 1)

theorem Zeno.tendsto_survival_mixed (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ)
    (htr : ρ.trace = 1) (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace)
      atTop (𝓝 1)

theorem Zeno.tendsto_zeno_state (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ : P * ρ * P = ρ)
    (htr : ρ.trace = 1) (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace⁻¹ •
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ))
      atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ))

theorem Zeno.tendsto_survival_density (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ0 : ρ.PosSemidef)
    (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    (∀ n : ℕ, 0 ≤ ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace ∧
        ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace ≤ 1) ∧
      Tendsto (fun n : ℕ =>
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace)
        atTop (𝓝 1)

theorem Zeno.tendsto_zeno_state_density (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (hρ0 : ρ.PosSemidef)
    (hρ : P * ρ * P = ρ) (htr : ρ.trace = 1) (t : ℝ) :
    (∀ n : ℕ, ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).PosSemidef) ∧
      (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).PosSemidef ∧
      (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ).trace = 1 ∧
      Tendsto (fun n : ℕ =>
          ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ).trace⁻¹ •
            ((P * evol H (t / n) * P) ^ n * ρ * ((P * evol H (t / n) * P) ^ n)ᴴ))
        atTop (𝓝 (evol (P * H * P) t * ρ * (evol (P * H * P) t)ᴴ))

theorem Zeno.quantum_zeno (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ψ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖star ψ ⬝ᵥ (evol H (t / n) *ᵥ ψ)‖ ^ (2 * n)) atTop (𝓝 1)
```

- `zeno_limit` is the product formula behind the rest. `A` is any element and `P` any idempotent, not necessarily an orthogonal projection, and no bound on `‖P‖` is assumed.
- `norm_zeno_sub_le` is an explicit bound when `‖P‖ ≤ 1` (for example an orthogonal projection in a C*-algebra). It is not in Facchi and Pascazio, who state uniform convergence for `t` in compact intervals after eq. (81); the bound gives that, since `‖A‖ = |t| ‖H‖` for `A = −itH`. The `O(1/n)` rate is known (see Related work), and the constant is not claimed to be sharp.
- `norm_zeno_operator_sub_le` and `tendsto_zeno_operator` are Section 5 on a Hilbert space, from the two theorems above. Facchi and Pascazio take `H` bounded and self-adjoint, the physical case; the theorems hold for any bounded `H`. An orthogonal projection has norm at most `1`.
- `zeno_dynamics` is eqs. (29)–(31), for any idempotent matrix `P` and any matrix `H`; the physical case is a Hermitian `H` and an orthogonal `P`. Matrices carry Mathlib's usual topology; no matrix norm appears in the statement.
- `tendsto_survival` is eqs. (28) and (33) for a pure state: `‖Vₙ ψ‖²` is the probability that a state `ψ` in the range of the orthogonal projection `P` is found there at all `n` measurements, and it tends to `1`.
- `tendsto_survival_mixed` and `tendsto_zeno_state` are the plain trace forms of eqs. (28), (33), (27) and (32). They hold for any matrix `ρ` with `PρP = ρ` and `tr ρ = 1`, positive or not: `tr(Vₙ ρ Vₙᴴ)` tends to `1`, and `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to `U_Z(t) ρ U_Z(t)ᴴ`, `U_Z(t) = e^{−it PHP}`. Without positivity the trace is only a complex number, not a probability: for `P = diag(1, 1, 0)`, `ρ = diag(2, −1, 0)` and `H = !![0, 0, 1; 0, 0, 0; 1, 0, 0]`, at `n = 1` and `t = π/2` it is `−1` (then `U(π/2)` swaps levels `0` and `2` up to a phase, and `V₁ = diag(0, 1, 0)`). So these two make no physical claim on their own.
- `tendsto_survival_density` and `tendsto_zeno_state_density` are the physical statements, for a density matrix `ρ` (`ρ.PosSemidef`, `PρP = ρ`, `tr ρ = 1`). Then `tr(Vₙ ρ Vₙᴴ)` is the probability that the system is found in the range of `P` at all `n` measurements. The theorem proves it is a real number in `[0, 1]` for every `n` (for a complex `z`, `0 ≤ z` and `z ≤ 1` in Mathlib's `ComplexOrder` say that `z` is real and in that interval) and that it tends to `1`. Each unnormalized state `Vₙ ρ Vₙᴴ` is positive semidefinite, the limit `U_Z(t) ρ U_Z(t)ᴴ` is a density matrix, and `Vₙ ρ Vₙᴴ / tr(Vₙ ρ Vₙᴴ)` tends to it. That quotient is the state after the `n` measurements when its trace is positive, as it is for all large `n`. When the trace is `0` the outcome has probability `0` and there is no state after it; Lean's convention `0⁻¹ = 0` then makes the quotient `0`. (For example `P = ρ = diag(1, 0)`, `H = σx`, `t = π/2`, `n = 1`: then `V₁ = 0`.)
- `quantum_zeno` is eq. (8): the probability that `ψ` survives `n` checks tends to `1`.

## Why it is of interest

The quantum Zeno effect is a named, classical result of quantum theory, from Misra and Sudarshan (1977), and Zeno dynamics is the basis of Zeno-based quantum control. As far as I could find (see Related work), it has no earlier machine-checked proof in general form. The mathematics of the bounded case is elementary (Facchi and Pascazio call it "very easy"), and the `O(1/n)` rate is known; what this entry adds is a checked statement of the bounded theory: the product formula for any idempotent, so also for the non-orthogonal spectral projections that arise for general quantum operations; the operator form on Hilbert space with an explicit rate; and the selective-measurement statements of Facchi and Pascazio's Section 3 (eqs. (27)–(33)), for pure states and density matrices. It is a formalization of known mathematics, not a new theorem or rate.

## The proof

1. **Tools** (`Zeno/Basic.lean`). `‖exp X‖ ≤ e^{‖X‖}`, `‖exp X − 1 − X‖ ≤ ‖X‖² e^{‖X‖}` and `(exp x)ⁿ = exp(n x)`, copied from my [lie-trotter-lean](https://github.com/zblore/lie-trotter-lean). Two telescoping bounds for `Sⁿ − Tⁿ`: one when `‖S‖, ‖T‖ ≤ C`, one with a bound on every power.
2. **The target** (`Zeno/Limit.lean`). Put `X = P exp(A/n) P`, `B = PAP` and `Y = P exp(B/n) P`. `B` commutes with `P`, so `Y = exp(B/n) P` and `Yⁿ = exp(B) P`.
3. **One step.** The first-order terms cancel, because `P(A/n)P = B/n = P(B/n)P`. So `X − Y = P(exp(A/n) − 1 − A/n)P − P(exp(B/n) − 1 − B/n)P`, which is `O(1/n²)`.
4. **Bounded powers, for any idempotent.** With `W = 1 + (exp(A/n) − 1)P` one has `X^{k+1} = P W^{k+1}`, and `‖exp(A/n) − 1‖ = O(1/n)`, so `‖X^k‖` stays bounded for `k ≤ n`. `Y` is the same construction with `B` in place of `A`. Telescoping gives `‖Xⁿ − Yⁿ‖ = O(1/n)`.
5. **The bound.** When `‖P‖ ≤ 1`, every step factor has norm at most `e^{‖A‖/n}`, and the telescoping gives `n · e^{‖A‖(n−1)/n} · 2(‖A‖/n)² e^{‖A‖/n} = 2‖A‖² e^{‖A‖}/n`.
6. **Operators** (`Zeno/Operator.lean`). In `E →L[ℂ] E`, `‖P‖² = ‖P*P‖ = ‖P‖` for an orthogonal projection, so `‖P‖ ≤ 1`; then steps 2–5 with `A = −itH`.
7. **Matrices** (`Zeno/Matrix.lean`). `zeno_limit` with `A = −itH`, using Mathlib's L∞ operator norm on matrices. The norm only enters the proof; it induces the usual topology.
8. **Survival and the state.** The limit vector is `e^{−it PHP} ψ`, because `Pψ = ψ`, and the limit matrix is `e^{−it PHP} ρ e^{it PHP}`, because `PρP = ρ` and `P` is Hermitian. `PHP` is Hermitian, so `e^{−it PHP}` is unitary and the limit trace is `1`. Then continuity, and division by a trace that tends to `1`.
9. **Density matrices** (`Zeno/Density.lean`). Write `ρ = ∑ₖ vₖ vₖᴴ`. Then `tr(Vₙ ρ Vₙᴴ) = ∑ₖ ‖Vₙ vₖ‖²`. An orthogonal projection does not increase the norm and `U(s)` preserves it, so this lies between `0` and `∑ₖ ‖vₖ‖² = tr ρ = 1`. Conjugation keeps a matrix positive semidefinite.
10. **The Zeno effect.** Take `P = ψψ†`. Then `(P U P)ⁿ ψ = ⟨ψ, Uψ⟩ⁿ ψ`, so the survival probability `‖Vₙ ψ‖²` of step 8 is `|⟨ψ, U(t/n) ψ⟩|^{2n}`.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that all eleven theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- **Options.** `Zeno/Basic.lean` raises `maxHeartbeats` to 800000 for the two exponential-series bounds copied from lie-trotter-lean (they time out without it). `Zeno/Matrix.lean` sets `backward.isDefEq.respectTransparency false` for `zeno_dynamics`, as Mathlib's own matrix-exponential file does for the same use of the scoped matrix norm. Neither changes what the kernel checks.
- **Controls.** `audit/Control.lean`:
  - direct computations of the definition, not through the theorems:
    - for a diagonal Hamiltonian, `evol` is the diagonal matrix of phases `e^{−isEᵢ}`. This fixes the sign convention;
    - for the qubit of Facchi–Pascazio eqs. (9)–(10), with `H = σx` and `ψ = |0⟩`, `⟨ψ, U(s) ψ⟩ = cos s`, computed by diagonalizing `σx` (`cos` is even, so this does not see the sign). So, unwatched, the qubit has left `|0⟩` completely at `t = π/2`;
    - for three levels, with `P = diag(1, 1, 0)` and a Hamiltonian coupling level `0` both to level `1` (inside the range of `P`) and to level `2` (outside it), so that `HP ≠ PH`: the Zeno limit `e^{−it PHP} P` takes level `0` to level `1` with amplitude `−i sin t`, and never to level `2`;
  - instances of the theorems:
    - the qubit's survival probability with `n` checks, `cos²ⁿ(t/n)`, tends to `1` (eq. (11)), by `quantum_zeno`;
    - `!![1, 1; 0, 0]` is an idempotent that is not Hermitian; with `H = σx` its corner `PHP` is `P` itself, and `zeno_dynamics` gives the limit `e^{−itP} P`;
    - for the three-level system the limit at `t = π/2` is not `P`, so the system is not frozen inside the range of `P`; and `tendsto_survival_mixed` applies to the mixed state `diag(1/2, 1/2, 0)`;
    - that state is a density matrix, so `tendsto_survival_density` applies too: its survival probability is a real number in `[0, 1]` for every `n`;
    - `diag(2, −1, 0)` meets the hypotheses of `tendsto_survival_mixed` but is not positive semidefinite. This is why the probability statements carry `ρ.PosSemidef`.

  A canary at the end confirms that the axiom audit catches `sorry`.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`.
- **Comparator.** `scripts/verify-comparator.sh` runs `lake comparator` in CI, sandboxed on Linux. It checks `Challenge.lean` against the proof and replays the proof through Lean's kernel, nanoda and con-ron.
  - I have run it locally on Windows, unsandboxed (`--inadvisably-no-sandbox`, with full paths to the nanoda and con-ron binaries in a copy of `comparator.json`), on 29 November 2026, on this version.
  - It ended "Your solution is okay!", with con-ron (34,442 declarations), nanoda and Lean's kernel all accepting the proof.
  - An unsandboxed run is not the trusted check. Palomar's own sandboxed run is authoritative; CI repeats it as an extra check.

## Scope

Covered: bounded generators in any complete normed algebra over `ℝ` with a unit of norm `1` (so every unital complex Banach algebra whose unit has norm `1`, including the bounded operators on any nonzero Hilbert space); any idempotent `P`; an explicit bound when `‖P‖ ≤ 1`; any bounded `H` (so bounded Hamiltonians) and orthogonal projections on a nonzero complex Hilbert space; finite-dimensional systems with Hermitian Hamiltonians, pure states and density matrices (and the plain trace limits for any `ρ` with `PρP = ρ` and `tr ρ = 1`), and selective projective measurements.

Not covered: unbounded Hamiltonians and the Misra–Sudarshan theorem; non-selective measurements (Facchi–Pascazio eqs. (25)–(26)); open systems and general quantum operations; the inverse Zeno effect; sharp constants in the bound; the survival probability and limit state on infinite-dimensional Hilbert spaces (only the operator limit is stated there).

## Related work

- **The mathematical literature.** The bounded case is classical and the rate is known:
  - T. Möbus and C. Rouzé, "Optimal convergence rate in the quantum Zeno effect for open quantum systems in infinite dimensions", *Ann. Henri Poincaré* 24 (2023) 1617–1659, prove the optimal `O(1/n)` rate for the Zeno sequence of a contraction and a `C₀`-contraction semigroup on a Banach space;
  - T. Möbus and M. M. Wolf, "Quantum Zeno effect generalized", *J. Math. Phys.* 60 (2019) 052201, treat bounded, time-dependent generators and general quantum operations with a spectral gap;
  - S. Becker, N. Datta and R. Salzmann, "Quantum Zeno effect in open quantum systems", *Ann. Henri Poincaré* 22 (2021) 3795–3840, refine the bounded-generator case and extend it to unbounded generators;
  - D. Burgarth, P. Facchi, H. Nakazato, S. Pascazio and K. Yuasa, "Quantum Zeno dynamics from general quantum operations", *Quantum* 4 (2020) 289, and D. Burgarth, P. Facchi, G. Gramegna and K. Yuasa, "One bound to rule them all: from Adiabatic to Zeno", *Quantum* 6 (2022) 737, give general Zeno dynamics and product formulas for Zeno control.

  In that literature the measurement is a quantum operation, and the projection it defines is in general not orthogonal; so allowing any idempotent `P` here is the expected generality, not a new idea. I have read the abstracts of these papers, not the papers in full.
- **My lie-trotter-lean** (Palomar `PALOMAR-2026-10-29-000016`) proves the Lie–Trotter product formula in the same setting. Three of its lemmas are copied into `Zeno/Basic.lean`, with their proofs, so that this repository does not depend on it.
- **My csd-lean4** proves a qubit case ([`QuantumZeno.lean`](https://github.com/zblore/csd-lean4/blob/c577ff6af2290d7c4b8d0d108ecad87739f6c77e/CsdLean4/Empirical/CSD/QuantumZeno.lean)): for `H = σx` and `ψ = |0⟩`, the survival probability `cos²ⁿ(t/n)` tends to `1` (`zeno_freezing`), with a quantitative lower bound. There `exp(−isσx)` is taken in closed form, not derived from the matrix exponential. Not imported here. The qubit control in `audit/Control.lean` derives `⟨0|exp(−isσx)|0⟩ = cos s` from the matrix exponential.
- **No earlier machine-checked proof of the general bounded Zeno product formula, or of Zeno dynamics, that I could find.** Searches on 27 and 28 November 2026, none of them proof that nothing else exists:
  - the Palomar registry, for Zeno, "frequent measurement", Misra, Sudarshan, Facchi and "watched pot" (revision 1413, no hits);
  - Mathlib, Physlib, QICLean, Lean-QIT, Lean-QuantumInfo, atlas-lean and cslib-frontier: no Zeno result (Physlib and QICLean have Lie–Trotter-type product formulas);
  - the Isabelle Archive of Formal Proofs: no Zeno entry;
  - GitHub code search for "Zeno" and "quantum Zeno" in Lean files, and for "quantum Zeno" in Coq and Isabelle files. Besides my csd-lean4 above, the hits were Zeno's paradoxes; natural-number lemmas named after Zeno; a scalar "Zeno threshold" identity, `gammaSq (1/√2) = 2` (bharathsrivats/fisher-lorentz-formalization); a two-step integer inequality named after the Zeno effect (FawadHa1der/theorem-atlas); and a Coq calculation with the survival probability `1 − (δt/τ)²` (Horsocrates/theory-of-systems-coq). None is this theorem.
  - The website pith.science lists a "Quantum Zeno Effect" derivation anchored in a Lean module of a library whose source is not public; I could not check what it proves.

## Files

- `Challenge.lean` states the eleven theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its eleven `sorry` warnings, as expected.
- `Zeno/Defs.lean`: the definition of `evol`, as in `Challenge.lean`, with the same imports.
- `Zeno/Basic.lean`: exponential bounds and telescoping.
- `Zeno/Limit.lean`: `zeno_limit` and `norm_zeno_sub_le`.
- `Zeno/Operator.lean`: `norm_zeno_operator_sub_le` and `tendsto_zeno_operator`.
- `Zeno/Matrix.lean`: `zeno_dynamics`, `tendsto_survival`, `tendsto_survival_mixed`, `tendsto_zeno_state` and `quantum_zeno`.
- `Zeno/Density.lean`: `tendsto_survival_density` and `tendsto_zeno_state_density`. `Solution.lean` re-exports all eleven.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## How it was made

I drafted the Lean with Claude Code. Two AI models reviewed an earlier commit, and one of them reviewed the changes since; see `formalization.yaml`.

## Licence

Apache 2.0.
