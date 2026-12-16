/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import DeeplyCriticalOrientedClique

/-!
# Axiom Verification (`DeeplyCriticalOrientedClique.Verify`)

Audits 8 explicitly listed declarations via `#print axioms`:
4 compared theorems in `comparator.json` plus 4 public supporting lemmas.
-/

-- Compared theorems (4)
#print axioms DeeplyCriticalOrientedClique.not_no_even_deeply_critical_oriented_clique
#print axioms DeeplyCriticalOrientedClique.dc12_deeply_critical
#print axioms DeeplyCriticalOrientedClique.dicClique_deeply_critical
#print axioms DeeplyCriticalOrientedClique.dc12_iff_dicClique_one

-- Public supporting lemmas (4)
#print axioms DeeplyCriticalOrientedClique.orientedColoring_lift_deleteArc
#print axioms DeeplyCriticalOrientedClique.deleteArc_not_colorable_below
#print axioms DeeplyCriticalOrientedClique.absolute_of_twoDipath
#print axioms DeeplyCriticalOrientedClique.coloring_of_witness
