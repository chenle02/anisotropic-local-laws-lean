<div align="center">

<img src="docs/assets/mark.svg" width="88" height="88" alt="">

# Anisotropic local laws in Lean

Lean 4 proofs of local laws and eigenvalue rigidity for<br>additively deformed quadratic random matrices

[![Documentation](https://img.shields.io/badge/docs-GitHub%20Pages-153e63)](https://chenle02.github.io/anisotropic-local-laws-lean/)
[![Lean](https://img.shields.io/badge/Lean-v4.35.0-153e63)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.35.0-153e63)](https://github.com/leanprover-community/mathlib4/tree/v4.35.0)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25850449.svg)](https://doi.org/10.5281/zenodo.25850449)
[![License](https://img.shields.io/badge/license-Apache--2.0-153e63)](LICENSE)

### [Read the documentation →](https://chenle02.github.io/anisotropic-local-laws-lean/)

[What is proved](https://chenle02.github.io/anisotropic-local-laws-lean/what-is-proved.html) ·
[All 74 statements](https://chenle02.github.io/anisotropic-local-laws-lean/verification.html) ·
[Notation](https://chenle02.github.io/anisotropic-local-laws-lean/notation.html) ·
[Build and check](https://chenle02.github.io/anisotropic-local-laws-lean/build.html)

</div>

This library is the companion of the paper *Anisotropic Local Laws for Additively Deformed Quadratic
Random Matrices* by Haoran Li and Le Chen. It treats the random matrix

```math
H = Z^{\mathsf T} A Z + B ,
```

where $`Z`$ is an $`n\times p`$ random matrix with independent, identically distributed, centred real entries
of variance $`1/n`$, and $`A`$, $`B`$ are deterministic real symmetric matrices. Both may be indefinite, and
they need not commute when $`p=n`$.

## What is proved

- **Local laws** for the resolvent, in every fixed direction and on average.
- **Eigenvalues:** with high probability, none outside a small neighbourhood of the support, isolated atoms with the right multiplicities, and rigidity at the extreme edges.
- **Applications:** error bounds for linear spectral statistics, and ridge-regularized matrices.

Each result has its own moment, tail, dimension and regularity assumptions.
[What is proved](https://chenle02.github.io/anisotropic-local-laws-lean/what-is-proved.html) shows the main theorems
beside the paper's statements, and the
[verification page](https://chenle02.github.io/anisotropic-local-laws-lean/verification.html) does so for all 74 numbered statements.

> [!IMPORTANT]
> - The paper is not posted yet. Statement numbers are those of an unposted version.
> - Lean checks the proofs. Whether a Lean statement says the same as the paper's statement was
>   judged by AI-assisted review, not by an independent human referee.
> - The matrices are real. Complex and quaternion entries are not treated.

## Build and verify

You need Git and [elan](https://github.com/leanprover/elan).

```sh
git clone https://github.com/chenle02/anisotropic-local-laws-lean
cd anisotropic-local-laws-lean
lake exe cache get      # download compiled Mathlib
lake build
```

The library contains no `sorry` and declares no axiom.
[Build and check](https://chenle02.github.io/anisotropic-local-laws-lean/build.html) explains how to repeat the full verification.

## Citation

Please cite the paper and this library ([doi:10.5281/zenodo.25850449](https://doi.org/10.5281/zenodo.25850449)); see [`CITATION.cff`](CITATION.cff) or "Cite this repository" on GitHub.

## Authors and AI disclosure

The authors of this package are Le Chen and Haoran Li. The mathematics is from their paper named above. Large language models, chiefly
Anthropic's Claude and OpenAI's GPT models, wrote essentially all of the Lean code and its
documentation under Le Chen's direction. Lean's kernel checked the proofs.

## Acknowledgments

Developed and verified with [lean-pkg](https://github.com/lean-pkg/lean-pkg) ([doi:10.5281/zenodo.23272098](https://doi.org/10.5281/zenodo.23272098)).
This work was completed in part with resources provided by the [Auburn University Easley Cluster](https://hpc.auburn.edu/hpc/docs/hpcdocs/build/html/easley/intro.html).

Licensed under the Apache License 2.0 ([`LICENSE`](LICENSE)); see [`NOTICE.md`](NOTICE.md).
