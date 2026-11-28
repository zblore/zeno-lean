# The quantum Zeno effect, in Lean

**Theorem** (quantum Zeno dynamics, bounded case; P. Facchi and S. Pascazio, "Quantum Zeno dynamics: mathematical and physical aspects", *J. Phys. A* 41 (2008) 493001, eqs. (27)–(33) and Section 5, eqs. (76)–(81)). If a projection `P` is measured `n` times during a time `t`, and the system evolves under `U(s) = e^{−isH}` in between, then

  `(P U(t/n) P)ⁿ → e^{−it PHP} P`  as `n → ∞`.

Measuring often enough stops a quantum system from leaving the measured subspace. Inside it the system still evolves, under the projected Hamiltonian `PHP`. In the rank-one case `P = ψψ†` this is the quantum Zeno effect, "a watched pot never boils": the probability `|⟨ψ, U(t/n) ψ⟩|^{2n}` of finding the system in `ψ` at every one of `n` checks tends to `1` (eq. (8)).

This repository proves it in Lean 4 with Mathlib: in any Banach algebra for any idempotent `P`, with an explicit rate when `‖P‖ ≤ 1`, and for finite-dimensional quantum systems in both physical forms.

This is the bounded case. The theorem of B. Misra and E. C. G. Sudarshan ("The Zeno's paradox in quantum theory", *J. Math. Phys.* 18 (1977) 756–763) is about unbounded Hamiltonians, and it assumes that the limit exists (Facchi–Pascazio, Section 10). It is not formalized here.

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

For a finite-dimensional system, with a basis indexed by a finite type `ι`, `evol H s = exp((−is) • H)` is `U(s) = e^{−isH}`:

```lean
theorem Zeno.zeno_dynamics (P H : Matrix ι ι ℂ) (hP : IsIdempotentElem P) (t : ℝ) :
    Tendsto (fun n : ℕ => (P * evol H (t / n) * P) ^ n) atTop (𝓝 (evol (P * H * P) t * P))

theorem Zeno.tendsto_survival (P H : Matrix ι ι ℂ) (hP : P.IsHermitian)
    (hPP : IsIdempotentElem P) (hH : H.IsHermitian) (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hPψ : P *ᵥ ψ = ψ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ i, ‖((P * evol H (t / n) * P) ^ n *ᵥ ψ) i‖ ^ 2) atTop (𝓝 1)

theorem Zeno.quantum_zeno (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (ψ : ι → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (t : ℝ) :
    Tendsto (fun n : ℕ => ‖star ψ ⬝ᵥ (evol H (t / n) *ᵥ ψ)‖ ^ (2 * n)) atTop (𝓝 1)
```

- `zeno_limit` is the product formula behind the rest. `A` is any element and `P` any idempotent, not necessarily an orthogonal projection, and no bound on `‖P‖` is assumed.
- `norm_zeno_sub_le` is an explicit rate when `‖P‖ ≤ 1` (for example an orthogonal projection in a C*-algebra). Since `‖A‖ = |t| ‖H‖` for `A = −itH`, the convergence is uniform for `t` in compact intervals, as Facchi and Pascazio state. The constant is not claimed to be sharp.
- `zeno_dynamics` is Facchi–Pascazio's eqs. (29)–(31), for any idempotent matrix `P` and any matrix `H`. Matrices carry Mathlib's usual topology; no matrix norm appears in the statement.
- `tendsto_survival` is eq. (33) for a pure state. `‖(P U(t/n) P)ⁿ ψ‖²` is the probability that a state `ψ` in the range of the orthogonal projection `P` is found there at all `n` measurements, and it tends to `1`.
- `quantum_zeno` is eq. (8): the probability that `ψ` survives `n` checks tends to `1`.

## The proof

1. **Tools** (`Zeno/Basic.lean`). `‖exp X‖ ≤ e^{‖X‖}`, `‖exp X − 1 − X‖ ≤ ‖X‖² e^{‖X‖}` and `(exp x)ⁿ = exp(n x)`, copied from my [lie-trotter-lean](https://github.com/zblore/lie-trotter-lean). Two telescoping bounds for `Sⁿ − Tⁿ`: one when `‖S‖, ‖T‖ ≤ C`, one with a bound on every power.
2. **The target** (`Zeno/Limit.lean`). Put `X = P exp(A/n) P`, `B = PAP` and `Y = P exp(B/n) P`. `B` commutes with `P`, so `Y = exp(B/n) P` and `Yⁿ = exp(B) P`.
3. **One step.** The first-order terms cancel, because `P(A/n)P = B/n = P(B/n)P`. So `X − Y = P(exp(A/n) − 1 − A/n)P − P(exp(B/n) − 1 − B/n)P`, which is `O(1/n²)`.
4. **Bounded powers, for any idempotent.** With `W = 1 + (exp(A/n) − 1)P` one has `X^{k+1} = P W^{k+1}`, and `‖exp(A/n) − 1‖ = O(1/n)`, so `‖X^k‖` stays bounded for `k ≤ n`. `Y` is the same construction with `B` in place of `A`. Telescoping gives `‖Xⁿ − Yⁿ‖ = O(1/n)`.
5. **The rate.** When `‖P‖ ≤ 1`, every step factor has norm at most `e^{‖A‖/n}`, and the telescoping gives `n · e^{‖A‖(n−1)/n} · 2(‖A‖/n)² e^{‖A‖/n} = 2‖A‖² e^{‖A‖}/n`.
6. **Matrices** (`Zeno/Matrix.lean`). `zeno_limit` with `A = −itH`, using Mathlib's L∞ operator norm on matrices. The norm only enters the proof; it induces the usual topology.
7. **Survival.** The limit vector is `e^{−it PHP} ψ`, because `Pψ = ψ`. `PHP` is Hermitian, so `e^{−it PHP}` is unitary and the limit probability is `1`.
8. **The Zeno effect.** Take `P = ψψ†`. Then `(P U P)ⁿ ψ = ⟨ψ, Uψ⟩ⁿ ψ`, so the probability in step 7 is `|⟨ψ, U(t/n) ψ⟩|^{2n}`.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that all five theorems use only `propext`, `Classical.choice` and `Quot.sound`.
- **Controls.** `audit/Control.lean`:
  - direct computations of the definition, not through the theorems. For a diagonal Hamiltonian `evol` is the diagonal matrix of phases `e^{−isEᵢ}`, which fixes the sign convention. For the qubit of Facchi–Pascazio eqs. (9)–(10), with `H = σx` and `ψ = |0⟩`, `⟨ψ, U(s) ψ⟩ = cos s`, computed by diagonalizing `σx`. So, unwatched, the qubit has left `|0⟩` completely at `t = π/2`;
  - the qubit's survival probability with `n` checks, `cos²ⁿ(t/n)`, tends to `1` (eq. (11)), by `quantum_zeno`;
  - `!![1, 1; 0, 0]` is an idempotent that is not Hermitian, and `zeno_dynamics` applies to it;
  - for `P = diag(1, 1, 0)` and `H = diag(0, 1, 0)` the Zeno limit at `t = π` is `diag(1, −1, 0) ≠ P`: the system is not frozen inside the range of `P`.

  A canary at the end confirms that the axiom audit catches `sorry`.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`.
- **Comparator.** `scripts/verify-comparator.sh` runs `lake comparator` in CI, sandboxed on Linux. It checks `Challenge.lean` against the proof and replays the proof through Lean's kernel, nanoda and con-ron.
  - I have run it locally on Windows, unsandboxed (`--inadvisably-no-sandbox`, with full paths to the nanoda and con-ron binaries in a copy of `comparator.json`), on 28 November 2026.
  - It ended "Your solution is okay!", with con-ron (21,106 declarations), nanoda and Lean's kernel all accepting the proof.
  - An unsandboxed run is not the trusted check. Palomar's own sandboxed run is authoritative; CI repeats it as an extra check.

## Scope

Covered: bounded generators in any complete normed algebra over `ℝ` with `‖1‖ = 1` (so every complex Banach algebra, and the bounded operators on any Hilbert space); any idempotent `P`; an explicit rate when `‖P‖ ≤ 1`; finite-dimensional systems with Hermitian Hamiltonians, pure states and selective projective measurements.

Not covered: unbounded Hamiltonians and the Misra–Sudarshan theorem; non-selective measurements; open systems and general quantum operations; the inverse Zeno effect; sharp constants in the rate.

## Related work

- **The rate is known.** T. Möbus and C. Rouzé, "Optimal convergence rate in the quantum Zeno effect for open quantum systems in infinite dimensions", *Ann. Henri Poincaré* 24 (2023) 1617–1659, prove the optimal `O(1/n)` rate for the Zeno sequence of a contraction and a `C₀`-contraction semigroup on a Banach space (from the abstract). D. Burgarth, P. Facchi, G. Gramegna and K. Yuasa, "One bound to rule them all: from Adiabatic to Zeno", *Quantum* 6 (2022) 737, derive product formulas for Zeno control from a universal bound. The rate here is not new mathematics; what is new is the machine-checked proof.
- **My lie-trotter-lean** (Palomar `PALOMAR-2026-10-29-000016`) proves the Lie–Trotter product formula in the same setting. Three of its lemmas are copied into `Zeno/Basic.lean`, with their proofs, so that this repository does not depend on it.
- **My csd-lean4** has a qubit toy ([`QuantumZeno.lean`](https://github.com/zblore/csd-lean4/blob/c577ff6af2290d7c4b8d0d108ecad87739f6c77e/CsdLean4/Empirical/CSD/QuantumZeno.lean)) with `H = σx`, where `exp(−isσx)` is taken in closed form, not derived. Not imported here. The qubit control in `audit/Control.lean` derives `⟨0|exp(−isσx)|0⟩ = cos s` from the matrix exponential.
- **No earlier formal proof of the quantum Zeno effect that I could find.** Searches on 27 and 28 November 2026, none of them proof that nothing else exists:
  - the Palomar registry, for Zeno, "frequent measurement", Misra, Sudarshan, Facchi and "watched pot" (revision 1413, no hits);
  - Mathlib, Physlib, QICLean, Lean-QIT, Lean-QuantumInfo, atlas-lean and cslib-frontier: no Zeno result (Physlib and QICLean have Lie–Trotter-type product formulas);
  - GitHub code search for "Zeno" in Lean files, and for "quantum Zeno" in Lean, Coq and Isabelle files. The hits are Zeno's paradoxes, natural-number lemmas named after Zeno, and a Coq calculation with the survival probability `1 − (δt/τ)²` (Horsocrates/theory-of-systems-coq), not this theorem.

## Files

- `Challenge.lean` states the five theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its five `sorry` warnings, as expected.
- `Zeno/Defs.lean`: the definition of `evol`, as in `Challenge.lean`.
- `Zeno/Basic.lean`: exponential bounds and telescoping.
- `Zeno/Limit.lean`: `zeno_limit` and `norm_zeno_sub_le`.
- `Zeno/Matrix.lean`: `zeno_dynamics`, `tendsto_survival` and `quantum_zeno`. `Solution.lean` re-exports them.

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

I drafted the Lean with Claude Code.

## Licence

Apache 2.0.
