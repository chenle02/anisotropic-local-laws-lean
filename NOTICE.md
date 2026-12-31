# Notice

Copyright 2026 Le Chen and Haoran Li. Licensed under the Apache License, Version 2.0 (see `LICENSE`).

- **Mathematics.** From the paper by Haoran Li and Le Chen named in `README.md`. Results of other
  authors are credited in the paper.
- **Shared code.** `AnisotropicLocalLaws/Stieltjes/StieltjesTransform.lean` was ported from
  [rmt-foundations-lean](https://github.com/chenle02/rmt-foundations-lean) (Apache-2.0, by Le Chen).
  Most of `Stieltjes/HerglotzRepresentation.lean`, `Stieltjes/Density.lean`,
  `Probability/CumulantRecursion.lean` and `SampleNorm/WalkCountMajorant.lean`, and parts of
  `Dyson/GlobalSolution.lean` and `Probability/PowerCounting.lean`, also appear there. Nothing is
  imported from it.
- **Dependencies.** Lean 4 and Mathlib (Apache-2.0), with the packages pinned in `lake-manifest.json`,
  each under its own license.
- **Tools.** Large language models wrote essentially all of the code and documentation, under human
  direction. Lean's kernel checked the proofs.
