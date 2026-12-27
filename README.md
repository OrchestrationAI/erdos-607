# Erdős Problem 607 — A strict upper bound for planar line-size sets

[C. M. Hong](https://github.com/cm-hong) · [OrchestrationAI.com](https://OrchestrationAI.com) · [ORCID](https://orcid.org/0009-0008-3012-2822)

[Paper and original Lean archive](https://doi.org/10.5281/zenodo.25678747) · [Problem 607](https://www.erdosproblems.com/607) · [Research catalogue](https://github.com/OrchestrationAI/mathematics)

## Result

For n ≥ 1, the number of distinct sets of line sizes attainable by n points in the real plane is strictly less than exp(2√(An)), where A = π²/12 + (log 2)²/2. A line size counts points on a line containing at least two points. Each size is counted once, regardless of how many lines have that size.

The comparison covers the strict upper bound only. The matching asymptotic lower bound and optimality in the paper use S. Manyama’s realization theorem and remain in the Zenodo supplement.

## Formal statements and proofs

[Challenge.lean](Challenge.lean) gives the definitions and statements. Its `sorry` placeholders are the targets for comparison. [Solution.lean](Solution.lean) contains the proofs, adapted from `Profile607.lean` in the Zenodo archive by adding a module header and public imports and declarations.

[comparator.json](comparator.json) selects these declarations for checking.

- `Profile607.erdos_607_strict`

## Reproduce the comparison

With Git and Elan installed, run these commands from the repository root. The project pins Lean 4.37.1 and Mathlib v4.37.1.

```sh
lake exe cache get
lake build
lake comparator
```

See [GitHub Actions](https://github.com/OrchestrationAI/erdos-607/actions) for the status of the Palomar mechanical preflight. The original audit logs are in the published archive. A successful preflight is separate from registry review and registration.

## Prior work and credits

E. Szemerédi, W. T. Trotter, Jr., [Extremal problems in discrete geometry](https://trotter.math.gatech.edu/papers/38.pdf). The paper also cites [an earlier Lean formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos607.lean).

C. M. Hong directed and reviewed the research. Orchestration AI, Orly AI, Anthropic and OpenAI assisted with proofs, literature searches, computation and drafting. See [formalization.yaml](formalization.yaml) for the scope and provenance of this project.

[Creative Commons Attribution 4.0 International](LICENSE)
