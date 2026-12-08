# Left to Solve Lean code

`Maxwell/Topology/Winding.lean`, `Maxwell/Dipole.lean`, and
`Maxwell/NeutralIndex.lean` adapt the covering-map lifts, signed-zero
cancellation, dipole expansion, and planar coordinates of Ian Qvist and
the Left to Solve contributors' accepted three-charge Maxwell proof.
The source pin is
[`d65335e4e534e186550b87b3aa9592082dc5a287`](https://github.com/lefttosolve2/open-math-agents/commit/d65335e4e534e186550b87b3aa9592082dc5a287)
from [PR 48385](https://github.com/lefttosolve2/open-math-agents/pull/48385).
We ported the relevant lemmas to this project's Mathlib revision,
regularized the three-source field in the chart, proved the signed
small-circle formulas, and specialized the index balance to the neutral
count. The general upper bound is independent of the neutral proof.

The earlier planar reduction in [PR 4126](https://github.com/lefttosolve2/open-math-agents/pull/4126)
by `senamakel` credits `harshshah1618` for the squared-norm Coulomb
differentiation technique. That technique informs `Maxwell.lean`.

The [upstream repository license](https://github.com/lefttosolve2/open-math-agents/blob/main/LICENSE)
is Apache-2.0. The [Left to Solve declaration index](https://wiki.lefttosolve.com/impact)
also identifies the repository's Lean files as Apache-2.0. The complete
license text is included in [left-to-solve-Apache-2.0.txt](left-to-solve-Apache-2.0.txt).
