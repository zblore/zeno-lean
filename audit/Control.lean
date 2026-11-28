/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Zeno

/-!
# Controls

Direct checks of the definition, not using the theorems:

* `evol_diagonal`: for a diagonal Hamiltonian, `evol H s` is the diagonal matrix of the phases
  `e^{−isEᵢ}`, so the sign convention is `U(s) = e^{−isH}`.
* `qubit_overlap`: for a qubit with `H = σx` and `ψ = |0⟩` (Facchi–Pascazio eqs. (9)–(10),
  with `Ω = 1`), `⟨ψ, U(s) ψ⟩ = cos s`, computed by diagonalizing `σx`.
* `qubit_unwatched`: so without intermediate checks the qubit has left `|0⟩` completely at
  `t = π/2`: the survival probability after one check is `0`.

Instances of the theorems:

* `qubit_zeno`: with `n` checks the survival probability is `cos²ⁿ(t/n)`, and it tends to `1`
  (Facchi–Pascazio eq. (11)), by `quantum_zeno` and `qubit_overlap`.
* `skew_isIdempotentElem`, `skew_not_isHermitian`: `!![1, 1; 0, 0]` is an idempotent that is not
  an orthogonal projection, and `zeno_dynamics` applies to it (`skew_zeno`).
* `three_level_not_frozen`: for `P = diag(1, 1, 0)` and `H = diag(0, 1, 0)`, the Zeno limit
  `e^{−iπ PHP} P = diag(1, −1, 0)` is not `P`: inside the range of `P` the system still evolves.

The canary at the end confirms that the axiom audit catches `sorry`.
-/

@[expose] public section

open NormedSpace Filter Topology Matrix

namespace Zeno.Control

/-- `evol` of a diagonal Hamiltonian is the diagonal matrix of phases `e^{−isEᵢ}`. -/
theorem evol_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℂ) (s : ℝ) :
    evol (diagonal E) s = diagonal fun i => Complex.exp (-(s : ℂ) * Complex.I * E i) := by
  unfold evol
  rw [← diagonal_smul, exp_diagonal]
  congr 1
  ext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  simp [mul_assoc]

/-- The Pauli matrix `σx`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The basis vector `|0⟩`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- The (unnormalized) Hadamard matrix, which diagonalizes `σx`. -/
def had : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

theorem had_inv : had⁻¹ = !![1 / 2, 1 / 2; 1 / 2, -1 / 2] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [had, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem isUnit_had : IsUnit had := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  simp [had]
  norm_num

theorem smul_σx (c : ℂ) : c • σx = had⁻¹ * diagonal ![c, -c] * had := by
  rw [had_inv, diagonal_fin_two]
  simp only [had, σx, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem exp_vec_two (a b : ℂ) : (exp ![a, b] : Fin 2 → ℂ) = ![Complex.exp a, Complex.exp b] := by
  ext i
  fin_cases i <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- `⟨0| e^{−isσx} |0⟩ = cos s`. -/
theorem qubit_overlap (s : ℝ) : star ket0 ⬝ᵥ (evol σx s *ᵥ ket0) = Real.cos s := by
  have hU : evol σx s = had⁻¹ * diagonal (exp ![-(s : ℂ) * Complex.I, (s : ℂ) * Complex.I]) *
      had := by
    unfold evol
    rw [smul_σx, exp_conj' _ _ isUnit_had, exp_diagonal]
    congr 3
    ext i
    fin_cases i <;> simp
  rw [hU, had_inv, exp_vec_two, diagonal_fin_two]
  simp only [had, Matrix.mul_fin_two]
  simp [ket0, dotProduct, mulVec, Fin.sum_univ_two]
  rw [Complex.cos, neg_mul]
  ring

/-- Unwatched, the qubit has left `|0⟩` at `t = π/2`: one check finds it there with
probability `0`. -/
theorem qubit_unwatched : ‖star ket0 ⬝ᵥ (evol σx (Real.pi / 2) *ᵥ ket0)‖ ^ 2 = 0 := by
  rw [qubit_overlap, Real.cos_pi_div_two]
  simp

theorem σx_isHermitian : σx.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σx]

theorem ket0_norm : ∑ i, ‖ket0 i‖ ^ 2 = 1 := by
  simp [ket0, Fin.sum_univ_two]

/-- Facchi–Pascazio eq. (11): with `n` checks the survival probability `cos²ⁿ(t/n)` tends
to `1`. -/
theorem qubit_zeno (t : ℝ) :
    Tendsto (fun n : ℕ => Real.cos (t / n) ^ (2 * n)) atTop (𝓝 1) := by
  refine (quantum_zeno σx σx_isHermitian ket0 ket0_norm t).congr fun n => ?_
  rw [qubit_overlap, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul]

/-- A non-orthogonal idempotent. -/
def skew : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]

theorem skew_isIdempotentElem : IsIdempotentElem skew := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, Matrix.mul_apply, Fin.sum_univ_two]

theorem skew_not_isHermitian : ¬ skew.IsHermitian := by
  intro h
  have := congr_fun (congr_fun h 0) 1
  simp [skew] at this

theorem skew_zeno (t : ℝ) :
    Tendsto (fun n : ℕ => (skew * evol σx (t / n) * skew) ^ n) atTop
      (𝓝 (evol (skew * σx * skew) t * skew)) :=
  zeno_dynamics skew σx skew_isIdempotentElem t

/-- The Zeno limit is dynamics, not freezing: for `P = diag(1, 1, 0)` and `H = diag(0, 1, 0)`,
`e^{−iπ PHP} P = diag(1, −1, 0) ≠ P`. -/
theorem three_level_not_frozen :
    evol (diagonal ![1, 1, 0] * diagonal ![0, 1, 0] * diagonal ![1, 1, 0]) Real.pi
        * diagonal ![1, 1, 0] ≠ (diagonal ![1, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) := by
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, evol_diagonal, diagonal_mul_diagonal]
  intro h
  have := congr_fun (congr_fun h 1) 1
  simp [Complex.exp_neg, Complex.exp_pi_mul_I] at this
  norm_num at this

end Zeno.Control

/-! ### Axioms of the controls -/

/-- info: 'Zeno.Control.qubit_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.qubit_overlap

/-- info: 'Zeno.Control.qubit_zeno' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.qubit_zeno

/--
info: 'Zeno.Control.three_level_not_frozen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.three_level_not_frozen

/-! ### The canary, last -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem canary : False := sorry

/-- info: 'canary' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms canary
