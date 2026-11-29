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
  `e^{−isEᵢ}`. This fixes the sign convention `U(s) = e^{−isH}`.
* `qubit_overlap`: for a qubit with `H = σx` and `ψ = |0⟩` (Facchi–Pascazio eqs. (9)–(10),
  with `Ω = 1`), `⟨ψ, U(s) ψ⟩ = cos s`, computed by diagonalizing `σx`. (Since `cos` is even,
  this does not see the sign convention.)
* `qubit_unwatched`: so without intermediate checks the qubit has left `|0⟩` completely at
  `t = π/2`: the survival probability after one check is `0`.
* `zeno_limit_three_level_10`, `zeno_limit_three_level_20`: for three levels, the projection
  `P3 = diag(1, 1, 0)` and a Hamiltonian `H3` coupling level `0` to levels `1` and `2`, with
  `H3 P3 ≠ P3 H3` (`H3_P3_ne`) and `P3 H3 P3 = K3` (`corner3`), the Zeno limit `e^{−is K3} P3`
  takes level `0` to level `1` with amplitude `−i sin s`, and never to level `2`. Computed by
  diagonalizing `K3`.

Instances of the theorems:

* `qubit_zeno`: with `n` checks the survival probability is `cos²ⁿ(t/n)`, and it tends to `1`
  (Facchi–Pascazio eq. (11)), by `quantum_zeno` and `qubit_overlap`.
* `skew_isIdempotentElem`, `skew_not_isHermitian`: `skew = !![1, 1; 0, 0]` is an idempotent that
  is not an orthogonal projection; with `H = σx`, `skew H skew = skew` (`skew_corner`), so
  `zeno_dynamics` gives the limit `e^{−it skew} skew` (`skew_zeno`).
* `three_level_zeno`: `(P3 U(t/n) P3)ⁿ → e^{−it K3} P3`; `three_level_not_frozen`: at `t = π/2`
  this limit is not `P3`, so inside the range of `P3` the system still evolves.
* `three_level_mixed`: `tendsto_survival_mixed` for the mixed state `diag(1/2, 1/2, 0)`.
* `three_level_density`: that state is a density matrix (`ρ3_posSemidef`), so by
  `tendsto_survival_density` its survival probability is a real number in `[0, 1]` for every `n`.
* `ρbad_not_posSemidef`: `diag(2, −1, 0)` meets the hypotheses of `tendsto_survival_mixed`
  (`ρbad_corner`, `ρbad_trace`) but is not a density matrix. So the algebraic theorems say
  nothing about probabilities, and the physical ones need `ρ.PosSemidef`.

The canary at the end confirms that the axiom audit catches `sorry`.
-/

@[expose] public section

open NormedSpace Filter Topology Matrix
open scoped ComplexOrder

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

/-- Here `PHP = P`: `skew σx skew = skew`. -/
theorem skew_corner : skew * σx * skew = skew := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew, σx, Matrix.mul_apply, Fin.sum_univ_two]

/-- So `zeno_dynamics` gives `(skew U(t/n) skew)ⁿ → e^{−it skew} skew` (which is `e^{−it} skew`). -/
theorem skew_zeno (t : ℝ) :
    Tendsto (fun n : ℕ => (skew * evol σx (t / n) * skew) ^ n) atTop
      (𝓝 (evol skew t * skew)) := by
  have h := zeno_dynamics skew σx skew_isIdempotentElem t
  rwa [skew_corner] at h

/-! ### Three levels, with `[H, P] ≠ 0` -/

/-- The projection onto the first two of three levels. -/
def P3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

/-- A Hamiltonian coupling level `0` to level `1` (inside the range of `P3`) and to level `2`
(outside it). -/
def H3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]

/-- `P3 H3 P3`: only the coupling inside the range of `P3` is left. -/
def K3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

theorem H3_P3_ne : H3 * P3 ≠ P3 * H3 := by
  intro h
  have := congr_fun (congr_fun h 2) 0
  simp [H3, P3, Matrix.mul_apply, Fin.sum_univ_three] at this

theorem corner3 : P3 * H3 * P3 = K3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P3, H3, K3, Matrix.mul_apply, Fin.sum_univ_three]

/-- A matrix diagonalizing `K3`. -/
def had3 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 0; 1, -1, 0; 0, 0, 1]

theorem had3_inv : had3⁻¹ = !![1 / 2, 1 / 2, 0; 1 / 2, -1 / 2, 0; 0, 0, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [had3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

theorem isUnit_had3 : IsUnit had3 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
  simp [had3]
  norm_num

theorem smul_K3 (c : ℂ) : c • K3 = had3⁻¹ * diagonal ![c, -c, 0] * had3 := by
  rw [had3_inv, diagonal_fin_three]
  simp only [had3, K3, Matrix.mul_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem exp_vec_three (a b c : ℂ) :
    (exp ![a, b, c] : Fin 3 → ℂ) = ![Complex.exp a, Complex.exp b, Complex.exp c] := by
  ext i
  fin_cases i <;> simp [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem evol_K3 (s : ℝ) : evol K3 s = had3⁻¹ *
    diagonal ![Complex.exp (-(s : ℂ) * Complex.I), Complex.exp ((s : ℂ) * Complex.I), 1] *
      had3 := by
  unfold evol
  rw [smul_K3, exp_conj' _ _ isUnit_had3, exp_diagonal]
  congr 2
  rw [show (![-(s : ℂ) * Complex.I, -(-(s : ℂ) * Complex.I), 0] : Fin 3 → ℂ)
      = ![-(s : ℂ) * Complex.I, (s : ℂ) * Complex.I, 0] by simp, exp_vec_three, Complex.exp_zero]

/-- The Zeno limit `e^{−is K3} P3` moves level `0` to level `1`, with amplitude `−i sin s`. -/
theorem zeno_limit_three_level_10 (s : ℝ) :
    (evol K3 s * P3) 1 0 = -(Complex.I * Real.sin s) := by
  rw [evol_K3, had3_inv, diagonal_fin_three]
  simp only [had3, P3, Matrix.mul_fin_three]
  simp
  rw [Complex.sin]
  simp only [neg_mul]
  linear_combination (Complex.exp (-((s : ℂ) * Complex.I)) - Complex.exp ((s : ℂ) * Complex.I)) / 2
    * Complex.I_sq

/-- and never to level `2`, although `H3` couples level `0` to it. -/
theorem zeno_limit_three_level_20 (s : ℝ) : (evol K3 s * P3) 2 0 = 0 := by
  rw [evol_K3, had3_inv, diagonal_fin_three]
  simp only [had3, P3, Matrix.mul_fin_three]
  simp

/-- The Zeno limit for `P3`, `H3`. -/
theorem three_level_zeno (t : ℝ) :
    Tendsto (fun n : ℕ => (P3 * evol H3 (t / n) * P3) ^ n) atTop (𝓝 (evol K3 t * P3)) := by
  have hP : IsIdempotentElem P3 := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P3, Matrix.mul_apply, Fin.sum_univ_three]
  have h := zeno_dynamics P3 H3 hP t
  rwa [corner3] at h

/-- The limit is dynamics, not freezing: at `t = π/2` it is not `P3`. -/
theorem three_level_not_frozen : evol K3 (Real.pi / 2) * P3 ≠ P3 := by
  intro h
  have := congr_fun (congr_fun h 1) 0
  rw [zeno_limit_three_level_10, Real.sin_pi_div_two] at this
  simp [P3] at this

theorem P3_isHermitian : P3.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P3]

theorem H3_isHermitian : H3.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H3]

/-- A mixed state in the range of `P3`. -/
noncomputable def ρ3 : Matrix (Fin 3) (Fin 3) ℂ := !![1 / 2, 0, 0; 0, 1 / 2, 0; 0, 0, 0]

/-- `tendsto_survival_mixed` applies to the mixed state `ρ3`: its hypotheses can be met. -/
theorem three_level_mixed (t : ℝ) :
    Tendsto (fun n : ℕ =>
        ((P3 * evol H3 (t / n) * P3) ^ n * ρ3 * ((P3 * evol H3 (t / n) * P3) ^ n)ᴴ).trace)
      atTop (𝓝 1) := by
  have hP : IsIdempotentElem P3 := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P3, Matrix.mul_apply, Fin.sum_univ_three]
  have hρ : P3 * ρ3 * P3 = ρ3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P3, ρ3, Matrix.mul_apply, Fin.sum_univ_three]
  have htr : ρ3.trace = 1 := by
    rw [Matrix.trace_fin_three]
    simp [ρ3]
    norm_num
  exact tendsto_survival_mixed P3 H3 P3_isHermitian hP H3_isHermitian ρ3 hρ htr t

theorem P3_isIdempotentElem : IsIdempotentElem P3 := by
  rw [IsIdempotentElem]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P3, Matrix.mul_apply, Fin.sum_univ_three]

theorem ρ3_corner : P3 * ρ3 * P3 = ρ3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P3, ρ3, Matrix.mul_apply, Fin.sum_univ_three]

theorem ρ3_trace : ρ3.trace = 1 := by
  rw [Matrix.trace_fin_three]
  simp [ρ3]
  norm_num

/-- `ρ3` is a density matrix. -/
theorem ρ3_posSemidef : ρ3.PosSemidef := by
  have h : ρ3 = diagonal ![1 / 2, 1 / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρ3]
  rw [h]
  refine PosSemidef.diagonal fun i => ?_
  fin_cases i <;> simp

/-- `tendsto_survival_density` applies to `ρ3`: for every `n` its survival probability is a real
number in `[0, 1]`. -/
theorem three_level_density (t : ℝ) (n : ℕ) :
    0 ≤ ((P3 * evol H3 (t / n) * P3) ^ n * ρ3 * ((P3 * evol H3 (t / n) * P3) ^ n)ᴴ).trace ∧
      ((P3 * evol H3 (t / n) * P3) ^ n * ρ3 * ((P3 * evol H3 (t / n) * P3) ^ n)ᴴ).trace ≤ 1 :=
  (tendsto_survival_density P3 H3 P3_isHermitian P3_isIdempotentElem H3_isHermitian ρ3
    ρ3_posSemidef ρ3_corner ρ3_trace t).1 n

/-- A matrix with `P3 ρ P3 = ρ` and trace `1` that is not a state. -/
noncomputable def ρbad : Matrix (Fin 3) (Fin 3) ℂ := !![2, 0, 0; 0, -1, 0; 0, 0, 0]

theorem ρbad_corner : P3 * ρbad * P3 = ρbad := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P3, ρbad, Matrix.mul_apply, Fin.sum_univ_three]

theorem ρbad_trace : ρbad.trace = 1 := by
  rw [Matrix.trace_fin_three]
  simp [ρbad]
  norm_num

/-- `ρbad` is not positive semidefinite: its entry `(1, 1)` is `−1`. -/
theorem ρbad_not_posSemidef : ¬ ρbad.PosSemidef := by
  intro h
  have h11 := h.diag_nonneg (i := 1)
  simp [ρbad] at h11
  norm_num [Complex.le_def] at h11

/-! ### The canary, last -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem canary : False := sorry

end Zeno.Control

/-! ### Axioms of the controls -/

/-- info: 'Zeno.Control.qubit_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.qubit_overlap

/-- info: 'Zeno.Control.qubit_zeno' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.qubit_zeno

/--
info: 'Zeno.Control.zeno_limit_three_level_10' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.zeno_limit_three_level_10

/--
info: 'Zeno.Control.three_level_not_frozen' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.three_level_not_frozen

/--
info: 'Zeno.Control.three_level_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.three_level_mixed

/--
info: 'Zeno.Control.three_level_density' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.three_level_density

/--
info: 'Zeno.Control.ρbad_not_posSemidef' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.Control.ρbad_not_posSemidef

/-- info: 'Zeno.Control.canary' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms Zeno.Control.canary
