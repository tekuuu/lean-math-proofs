# Maxwell equilibrium proofs

From this directory run

    lake exe cache get
    lake clean maxwell_equilibria
    lake build
    lake env lean Audit.lean

The project pins Lean 4.34.0 and Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. The manifest locks the transitive
package revisions. The [statement audit](theorems.txt) prints the complete
target propositions, including the definitions of equilibrium, nondegeneracy
and Morse index. The [build and axiom report](verification.txt) records the
clean build and the transitive axioms of the principal theorems.

## Coverage of the manuscript

| Manuscript | Lean verification |
| --- | --- |
| Theorem 1 and Sections 2–3 | [Maxwell.Neutral](Maxwell/Neutral.lean) proves existence, uniqueness, planarity, nondegeneracy, the saddle classification in both dimensions, and both ambient Morse indices. [Maxwell.ForcePlane](Maxwell/ForcePlane.lean) proves the negative directional value and positive trace using the same strict Jensen inequalities as the paper. |
| Section 4 | [Maxwell.DipoleRemainder](Maxwell/DipoleRemainder.lean) gives the uniform fourth-order bound and the normalized dipole circle. [Maxwell.Topology.Circulation](Maxwell/Topology/Circulation.lean) identifies the angular integral with the change of argument and applies [Stokes on the perforated disc](Maxwell/Topology/DiscStokes.lean). [Maxwell.NeutralIndex](Maxwell/NeutralIndex.lean) uses the resulting signs of the three kinds of boundary circle to count the equilibria. |
| Equilateral example | [Maxwell.Equilateral](Maxwell/Equilateral.lean) checks the explicit vertical field, the existence of an equilibrium outside the triangle, the charge normalization, and uniqueness. |
| Section 5 | [Maxwell.Disc](Maxwell/Disc.lean) identifies the Hessian with the quadratic form of the trace-one matrix, checks the characteristic roots and the anisotropy criterion, and proves the strict cubic-moment inequality at the weak threshold. |
| Section 6 | [Maxwell.Shape](Maxwell/Shape.lean) checks Heron's identity, the determinant formula, and the realization of the lengths by noncollinear sites. Its four-variable proof uses that realization and applies the physical closed-edge-disc theorem. |

Kintali's cited edge-disc proposition identifies the closed discs and
their boundary levels. The Lean result applies throughout the weak
sublevel, including equality. Historical and bibliographic statements
remain referenced to their original sources.

The principal derivations use only `propext`, `Classical.choice` and
`Quot.sound`. The [third-party notes](references/third-party/README.md)
record the source and license of the reused chart and winding code.
