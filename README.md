# Dimension-free bounds for Hardy–Littlewood maximal functions over unconditional convex bodies

A complete Lean 4 formalization of the numbered theorems, propositions, lemmas and corollaries in the article by **Mariusz Mirek, Jakub Niksiński, Tomasz Z. Szarek and Błażej Wróbel**.

**Paper:** [arXiv:2612.25621](https://arxiv.org/abs/2612.25621) (2026)  
**Formalization:** v1.0.0 (RC2 proof sources) · Lean 4.36.0 · Mathlib v4.36.0

The formalization has no `sorry`-based proofs and uses no additional mathematical axioms. The main results have been checked by Lean's kernel and independently by Nanoda.

## Main results

For every real $p>1$, there is a finite constant $C_p$ such that

$$
\|M_G f\|_{L^p(\mathbb R^d)}\le C_p\|f\|_{L^p(\mathbb R^d)}
$$

for every positive integer $d$, every unconditional convex body $G\subset\mathbb R^d$ (invariant under coordinatewise sign changes), and every complex-valued $f\in L^p(\mathbb R^d)$. Here

$$
M_G f(x)=\sup_{t>0}\left|\frac{1}{|G|}\int_G f(x-ty)\,dy\right|.
$$

The constant is independent of both $d$ and $G$. The second main theorem gives the corresponding bound for

$$
M_\mu f(x)=\sup_{t>0}\left|\int_{\mathbb R^d} f(x-ty)\,d\mu(y)\right|
$$

uniformly over all dimensions and unconditional log-concave probability measures $\mu$, including measures supported on proper subspaces. The sharp uniform constants for the two classes coincide. The suprema are over all positive real radii, not merely a countable or dyadic family.

The statements of both main theorems are specified independently in [Article.lean](Unconditional/Statement/Article.lean), which imports only Mathlib modules. Their joint proof is [`Unconditional.main`](Unconditional.lean):

```lean
Unconditional.main : Article.Theorem11 ∧ Article.Theorem12
```

The conclusion does not assume any of the geometric or analytic estimates used in the proof. [PaperCheck.lean](Unconditional/Statement/PaperCheck.lean) connects the operator-norm statements to the explicit $L^p$ bounds. `PaperCheck.sharpEquality` gives equality of the optimal uniform constants.

## Getting started

Install Lean via [elan](https://github.com/leanprover/elan) (or provide the matching toolchain on your `PATH`), as well as Git and Bash. The [toolchain file](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean, Mathlib and the exact revisions of its dependencies. No other mathematical library or manuscript source is required.

```bash
git clone https://github.com/wrobelbla/Unconditional-Lean.git
cd Unconditional-Lean
lake exe cache get
lake --wfail build
```

The cache command is optional if Mathlib and its dependencies are already built. Allow sufficient disk space for the toolchain and Mathlib. To reproduce the first release exactly, run `git checkout v1.0.0` before building.

To check the formal statements, create a file called `Reader.lean` in the project directory:

```lean
module

import Unconditional

#print Article.Theorem11
#print Article.Theorem12
#check Unconditional.main
#print axioms Unconditional.main
#check PaperCheck.sharpEquality
```

Run `lake env lean Reader.lean`. The axiom report for `Unconditional.main` is:

```text
'Unconditional.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard Lean foundations for classical mathematics, not assumptions specific to the paper.

## Verification

The repository includes a [GitHub Actions workflow](.github/workflows/verify.yml) that builds the formalization with the pinned toolchain and runs `verify.sh --nanoda`. It is configured to run on pushes to `main`, version tags, pull requests to `main`, and manual dispatch. The workflow uses a fresh project build, the Mathlib dependency cache, and read-only repository permissions. See the [workflow runs](https://github.com/wrobelbla/Unconditional-Lean/actions/workflows/verify.yml).

The following checks succeeded for the RC2 proof sources included unchanged in v1.0.0:

| Check | Result |
|---|---|
| `lake --wfail build` | Successful, with no Lean or Lake warnings |
| Lean dependency audit | 2,749 theorem entries across 164 project modules |
| Lean kernel replay | All project theorems successfully replayed |
| Nanoda, independent checker | 64,425 declarations checked without errors |
| Numbered results from the two manuscript versions | 20 formalized results |

The count of project theorem entries includes private and auxiliary declarations. The Nanoda count is different: it covers 59 selected target declarations and their transitive dependencies, including declarations from Mathlib and Lean's foundations. It is not a count of theorems in the article or the project.

### Reproduce the Lean checks

```bash
bash verify.sh
```

[verify.sh](verify.sh) runs the strict build and three complementary checks:

- [Statements.lean](checks/Statements.lean) verifies theorem signatures and prints their axiom dependencies, including the main statements and the equality of optimal constants.
- [Dependencies.lean](checks/Dependencies.lean) checks the transitive axiom dependencies of all project theorems, including private declarations. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](checks/Replay.lean) replays the project declarations in a fresh kernel environment containing only the external imports. It reads all parts of the compiled modules, including private proof terms, to check that no project theorem is omitted.

### Reproduce the independent Nanoda check

The Lean 4.36.0 toolchain includes the exporter `leanexport` and the independent checker `nanoda_bin`. Ensure that the actual toolchain binaries are on `PATH` (particularly when using elan), then run:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
bash verify.sh --nanoda
```

The script exports the declarations in [targets.txt](checks/targets.txt), together with their transitive dependencies, and checks them using Nanoda and [nanoda.json](checks/nanoda.json). These executables are used only for verification and are not dependencies of the mathematical proof. Each invocation of `verify.sh` creates a fresh temporary directory for the logs (and, with Nanoda, the proof export) and prints its location.

## Correspondence with the paper

The table follows the numbering of the first manuscript version. The additional Prékopa–Leindler theorem in the other manuscript version is listed below the table. The main results and all numbered supporting results in those two manuscripts are formalized. The scope does not include every unnumbered remark, historical assertion, example or intermediate line of the text.

| v1 | Declaration | Scope |
|---|---|---|
| 1.1 | `Unconditional.theorem11` | Uniform probability on unconditional convex bodies |
| 1.2 | `Unconditional.theorem12` | Unconditional log-concave probability measures |
| 2.1 | `Unconditional.Diagonal.lemma21` | Countable diagonal estimate on a measure space |
| 2.2 | `PaperCheck.prop22` | Small rectangles and joint tails |
| 2.3 | `PaperCheck.prop23` | Square functions for products of heat operators |
| 3.1 | `PilotLean.Check.fourier` | Exponential decay with prefactor one |
| 3.2 | `PaperCheck.prop32` | Bounded coordinates on any subset |
| 3.3 | `PaperCheck.prop33` | Inverse-frequency product estimate |
| 4.1 | `Paper45.lemma41` | Hilbert space bound including zero step |
| 4.2 | `Paper45.lemma42` | Square-root heat multiplier |
| 4.3 | `Paper45.theorem43` | First part of the splitting |
| 5.1 | `Paper45.theorem51` | Boundary square function for all $1<q<\infty$ |
| 5.2 | `Paper45.lemma52` | Short sections and inverse moments |
| 5.3 | `Paper45.lemma53` | Almost everywhere estimate on arbitrary $L^r$ data |
| 5.4 | `Paper45.lemma54` | Bourgain's double sum for any coordinate subset |
| 5.5 | `Paper45.corollary55_smoothing`, `Paper45.corollary55`, `Paper45.corollary55_heat` | All three estimates, including the one without Gaussian smoothing |
| 5.6 | `Paper45.lemma56` | Short sections with common scalar input |
| 6.1 | `PaperCheck.Six.lemma61` | Both column estimates with the scalar norm at $q$ |
| 6.2 | `PaperCheck.Six.corollary62` | Second estimate and subpower growth |

In the other manuscript version, Prékopa–Leindler is Theorem 2.2 (`PaperCheck.prekopaLeindler`). The two subsequent propositions shift to numbers 2.3 and 2.4. The remaining results agree mathematically. The almost-everywhere form is `PaperCheck.prekopaLeindler_ae`; `PaperCheck.PL.extended` and `PaperCheck.PL.essential` allow infinite integrals. See also `PaperCheck.PL.brunnMinkowski`, `PaperCheck.PL.marginal` and `PaperCheck.PL.convolution`. The latter two use nonnegative integrals with values in the extended reals; the marginal theorem assumes measurable sections.

The repository also includes the coordinate-projection bounds $1/\sqrt{6}\le |G_i|\le \sqrt{\pi e}$ used in Section 5 (`Paper45.projection_lower` and `Paper45.projection_upper`), and the subpower growth bound for every $p>1$ (`PaperCheck.Six.orderOne`).

## Reading the formalization

| Path | Contents |
|---|---|
| [Unconditional.lean](Unconditional.lean) | Public entry point and the main theorems |
| [Defs.lean](Unconditional/Defs.lean), [Article.lean](Unconditional/Statement/Article.lean) | Mathematical definitions and independent statements |
| [PaperCheck.lean](Unconditional/Statement/PaperCheck.lean) | Equivalence of formulations and equality of constants |
| [MainResults.lean](Unconditional/Proofs/MainResults.lean) | Assembly of the main proof |
| [Section123.lean](Unconditional/Statement/Section123.lean), [Section45.lean](Unconditional/Statement/Section45.lean), [Section6.lean](Unconditional/Statement/Section6.lean) | Statements and proofs corresponding to the numbered results |
| [Proofs](Unconditional/Proofs), [Supplement](Unconditional/Supplement) | Supporting analysis, geometry and further formal results |
| [checks](checks) | Independent statement, dependency and replay checks |

The library uses the new Lean module system throughout its 164 modules. Public imports provide the client interface through `import Unconditional`. The original `PilotLean` namespace is retained for many supporting lemmas. Earlier conditional reductions remain in [Paper.lean](Unconditional/Paper.lean), but the main proof does not depend on `Unconditional.paper_main` or `PilotLean.Check.originalRoute`.

Some arguments use alternative proofs of the estimates in the article. For example, [HeatMultiplier.lean](Unconditional/Proofs/HeatMultiplier.lean) establishes the specific multiplier bound needed in place of a more general holomorphic functional calculus; [Globalization.lean](Unconditional/Proofs/Globalization.lean) provides an alternative route to global estimates. The finite product `Fin d → ℝ` is related to Euclidean space by isometric changes of variables on the corresponding Lebesgue $L^p$ spaces.

For singular probability measures, the representative of an $L^p$ function requires care. For fixed $f$ and $\mu$, the integrals defining the maximal function exist for almost every $x$ simultaneously for all $t>0$. See `PaperCheck.integrals12`, `PaperCheck.congr12` and [ExceptionalPoint.lean](Unconditional/Statement/ExceptionalPoint.lean).

The formal checks verify the stated Lean propositions. Assessing their correspondence to the article also requires reading the mathematical definitions and theorem statements.

## Citation and AI assistance

Please cite the mathematical article when referring to its results:

```bibtex
@article{MirekNiksinskiSzarekWrobel2026,
  author  = {Mirek, Mariusz and Niksi{\'n}ski, Jakub and Szarek, Tomasz Z.
             and Wr{\'o}bel, B{\l}a{\.z}ej},
  title   = {Dimension-free bounds for {Hardy--Littlewood} maximal functions
             over unconditional convex bodies},
  year    = {2026},
  journal = {arXiv preprint arXiv:2612.25621},
  url     = {https://arxiv.org/abs/2612.25621}
}
```

The Lean formalization was initiated by Błażej Wróbel and was developed with substantial assistance from AI coding agents, including implementation of proof terms, construction of alternative formal arguments, and development and execution of verification checks. This describes the formalization process separately from the authorship of the mathematical article. For AI assistance in the underlying mathematical research, see the AI statement in the article itself.

Machine-readable citation metadata is available in [CITATION.cff](CITATION.cff). The preferred citation is the mathematical article listed above.

## License

The Lean formalization is licensed under the [Apache License, Version 2.0](LICENSE) (SPDX: `Apache-2.0`). This license applies to the repository's formalization; it does not change the license of the mathematical article or of third-party dependencies.
