---
title: Anisotropic local laws in Lean
permalink: /
---

<section class="hero" markdown="1">

# Anisotropic local laws in Lean

<p class="lead">Lean 4 proofs, on top of Mathlib, of the results of the paper <em>Anisotropic Local Laws for Additively Deformed Quadratic Random Matrices</em> by Haoran Li and Le Chen.</p>

<p class="actions"><a class="button" href="https://github.com/chenle02/anisotropic-local-laws-lean">GitHub repository</a> <a class="button secondary" href="{{ '/what-is-proved.html' | relative_url }}">What is proved</a> <a class="button secondary" href="{{ '/verification.html' | relative_url }}">All statements in Lean</a></p>

</section>

The paper treats the random matrix

```math
\mathbf H=\mathbf Z^{\mathsf T}A\mathbf Z+B,
```

where $`\mathbf Z`$ is an $`n\times p`$ matrix with independent, identically distributed, centred real entries of variance $`1/n`$, and $`A`$, $`B`$ are deterministic real symmetric matrices. Both may be indefinite, and for $`p=n`$ they need not commute.

## Results

The results hold under the standing assumptions of the paper: bounds on the fourth moment and on the largest entry of $`\mathbf Z`$, on the norms of $`A`$ and $`B`$, and on the ratio $`p/n`$. The page [What is proved](what-is-proved.html) states them in full.

- **Local laws.** The resolvent of $`\mathbf H`$ is close to an explicit deterministic matrix in every fixed direction, and its normalized trace to a deterministic function. This holds on the full spectral domain when all edges and bulk components are regular, near a single regular edge, in a single regular bulk component, and at a fixed positive distance from the support with no regularity assumption on the edges.
- **Eigenvalues.** When the edges are regular, with high probability no eigenvalue lies outside a small neighbourhood of the support, and isolated atoms have the predicted multiplicities. At an end of the support that is a regular edge, the eigenvalues are rigid.
- **Applications.** Error bounds for linear spectral statistics, and local laws for ridge-regularized matrices.

Every numbered definition, lemma, proposition, theorem and corollary of the paper has a counterpart in Lean, listed on the verification page.

## Find your way

<div class="cards">
<div class="card"><h4><a href="{{ '/what-is-proved.html' | relative_url }}">What is proved</a></h4><p>The main theorems: the statement in the paper, the Lean statement, and the differences between them.</p></div>
<div class="card"><h4><a href="{{ '/verification.html' | relative_url }}">All statements</a></h4><p>Each numbered statement beside its Lean theorems, with the checks that were run and their receipts.</p></div>
<div class="card"><h4><a href="{{ '/coverage.html' | relative_url }}">Coverage table</a></h4><p>The same list in short form, with notes.</p></div>
<div class="card"><h4><a href="{{ '/notation.html' | relative_url }}">Notation</a></h4><p>The notation and definitions of the paper.</p></div>
<div class="card"><h4><a href="{{ '/build.html' | relative_url }}">Build and check</a></h4><p>How to build the library, repeat the checks, and read the names in the theorems.</p></div>
<div class="card"><h4><a href="https://github.com/chenle02/anisotropic-local-laws-lean">Source code</a></h4><p>The GitHub repository with the Lean files.</p></div>
<div class="card"><h4><a href="https://github.com/chenle02/anisotropic-local-laws-lean/blob/main/CITATION.cff">How to cite</a></h4><p>The citation record of this library and of the paper.</p></div>
</div>

## What the checks show

Lean checks that each proof is correct. It does not check that a Lean statement says the same as the statement in the paper. That comparison was made by AI-assisted review, not by an independent human referee, so the pages with the theorems show both statements. Large language models wrote essentially all of the Lean code under Le Chen's direction.

## Use it

```sh
git clone https://github.com/chenle02/anisotropic-local-laws-lean
cd anisotropic-local-laws-lean
lake exe cache get
lake build
```

[Build and check](build.html) explains the full verification.

> The paper is not posted yet. The statement numbers on this site are those of an unposted version.
