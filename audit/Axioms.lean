/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Zeno

/-!
# Axioms of the main results

Fails if any theorem of `Challenge.lean` comes to depend on anything beyond Lean's three standard
axioms.
-/

/-- info: 'Zeno.zeno_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.zeno_limit

/-- info: 'Zeno.norm_zeno_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.norm_zeno_sub_le

/-- info: 'Zeno.zeno_dynamics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.zeno_dynamics

/-- info: 'Zeno.tendsto_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.tendsto_survival

/-- info: 'Zeno.quantum_zeno' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.quantum_zeno

/--
info: 'Zeno.tendsto_survival_mixed' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.tendsto_survival_mixed

/-- info: 'Zeno.tendsto_zeno_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.tendsto_zeno_state

/--
info: 'Zeno.tendsto_survival_density' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.tendsto_survival_density

/--
info: 'Zeno.tendsto_zeno_state_density' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.tendsto_zeno_state_density

/--
info: 'Zeno.norm_zeno_operator_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.norm_zeno_operator_sub_le

/--
info: 'Zeno.tendsto_zeno_operator' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Zeno.tendsto_zeno_operator
