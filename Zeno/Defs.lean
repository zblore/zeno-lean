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
# Definitions

The time evolution of a finite-dimensional quantum system, as in `Challenge.lean`. The imports are
those of `Challenge.lean`, so that the statements elaborate with the same instances.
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
