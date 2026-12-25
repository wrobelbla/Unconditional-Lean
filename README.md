# Dimension-free bounds for Hardy–Littlewood maximal functions over unconditional convex bodies

Lean 4 formalization of the results of Mariusz Mirek, Jakub Niksiński, Tomasz Z. Szarek and Błażej Wróbel. Numbering follows the manuscript `ArXiv_v1.tex`. The table also identifies the extra theorem in `ArXiv.tex`. The two source manuscripts are not needed to build the library.

For each real $1<p<\infty$, one finite constant $C_p$ bounds the centered maximal operator on complex $L^p(\mathbb R^d)$ for every positive dimension and every unconditional convex body. The second theorem covers unconditional log-concave probability measures, including measures carried by proper subspaces. The supremum runs over all positive real radii. The absolute value is taken after integration. The sharp uniform constants, with a supremum over dimensions, coincide.

## Build and check

Use Lean and Mathlib v4.36.0. The toolchain file fixes the Lean version. The Lake manifest pins Mathlib and its dependencies. Run these commands in the directory containing `lakefile.toml`, with Lean available through elan or the matching toolchain on PATH.

```bash
lake exe cache get
lake build
bash verify.sh
```

The cache command is optional when Mathlib and its dependencies have already been built. For a fresh checkout allow sufficient disk space for the toolchain and Mathlib. The project requires no separate source archive. All 164 library modules use Lean’s module system. Public imports preserve the interface available through `import Unconditional`. The public sections expose definitions for unfolding. Private declarations retain their original scope. The project treats Lean warnings as errors. The verification script also runs `lake --wfail build`, so a warning from Lake itself fails the check.

A minimal reader file is

```lean
module

import Unconditional

#print Article.Theorem11
#print Article.Theorem12
#print Article.bodies
#print Article.laws
#check Unconditional.main
#print axioms Unconditional.main
#check PaperCheck.sharpEquality
```

The entry point has type `Unconditional.main : Article.Theorem11 ∧ Article.Theorem12`. Neither the geometry nor the analytic inputs appear as hypotheses. [Article.lean](Unconditional/Statement/Article.lean) is the independent statement of the problem using only Mathlib imports. [PaperCheck.lean](Unconditional/Statement/PaperCheck.lean) proves equivalence to the operator bounds on representatives, for any fixed constant and exponent. The explicit estimates are `PilotLean.Check.body_expanded` and `PilotLean.Check.law_expanded`.

## Theorems in the paper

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

The second source `ArXiv.tex` inserts Prékopa–Leindler as Theorem 2.2. Its pointwise form is `PaperCheck.prekopaLeindler`. The version for almost every pair is `PaperCheck.prekopaLeindler_ae`. The extended forms `PaperCheck.PL.extended` and `PaperCheck.PL.essential` allow infinite integrals. See also `PaperCheck.PL.brunnMinkowski`, `PaperCheck.PL.marginal` and `PaperCheck.PL.convolution`. The last two use nonnegative integrals with values in the extended reals. The marginal theorem assumes measurable sections. The two propositions in Section 2 then have numbers 2.3 and 2.4. The statements of the other results agree mathematically.

`Paper45.projection_lower` and `Paper45.projection_upper` give $1/\sqrt{6}\le |G_i|\le \sqrt{\pi e}$ for coordinate projections in Section 5. `PaperCheck.Six.orderOne` supplies the subpower bound for every $p>1$.

## How to read the proof

1. Start with [Defs.lean](Unconditional/Defs.lean) and [Article.lean](Unconditional/Statement/Article.lean). The finite product `Fin d → ℝ` and Euclidean space use isometric changes of variables on the corresponding Lebesgue $L^p$ spaces.
2. [MainResults.lean](Unconditional/Proofs/MainResults.lean) assembles the estimates. Read `geometry`, `fourier`, `full`, `first`, `classicalEstimates`, `operators`, `directRoute` and `result`. The `PilotLean` namespace keeps the names of the original proofs. They are regular Lake modules in [Proofs](Unconditional/Proofs).
3. [Paper.lean](Unconditional/Paper.lean) records earlier conditional reductions. In particular `Unconditional.paper_main` and `PilotLean.Check.originalRoute` have explicit hypotheses. The closed proof uses [HeatMultiplier.lean](Unconditional/Proofs/HeatMultiplier.lean) for the specific multiplier needed in the paper. It does not depend on either conditional theorem or on a general holomorphic functional calculus.
4. [Section123.lean](Unconditional/Statement/Section123.lean), [Section45.lean](Unconditional/Statement/Section45.lean) and [Section6.lean](Unconditional/Statement/Section6.lean) include further results in the ranges stated in the paper. Some are stronger than the special cases used in the main proof. The local estimates and [Globalization.lean](Unconditional/Proofs/Globalization.lean) give an alternative to the global intermediate bounds in the introduction.
5. The quantifiers for singular laws matter. For fixed $f$ and $\mu$, the integrals exist for almost every $x$ simultaneously for all $t>0$. See `PaperCheck.integrals12`, `PaperCheck.congr12` and the counterexample to everywhere existence in [ExceptionalPoint.lean](Unconditional/Statement/ExceptionalPoint.lean). The outer supremum in Theorem 1.2 ranges over $\mu$.

## Verification

[verify.sh](verify.sh) runs the default build, prints theorem signatures and axioms, checks the transitive axiom dependencies of every project theorem and replays the project in a fresh kernel environment. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The checks distinguish a theorem's hypotheses from axioms. They also check that the comparisons and equality of constants are independent of the main result. [Statements.lean](checks/Statements.lean) checks the public interface as a client module. [Dependencies.lean](checks/Dependencies.lean) inspects the full environment, including private declarations. [Replay.lean](checks/Replay.lean) loads the exported, server and private parts of each compiled module so it can check proof terms. Both checks reject legacy modules within this project. The module count in both checks is intentional. When adding a module, import it from the library and update both counts.

An additional independent check is available with `bash verify.sh --nanoda` when `leanexport` and `nanoda_bin` are on PATH. The script exports the declarations in [targets.txt](checks/targets.txt) and their transitive dependencies, including Mathlib. It runs Nanoda with [nanoda.json](checks/nanoda.json) and saves the export and logs in the temporary directory printed on startup. These executables are only used for verification. The default check requires Bash, Lean and the Lake dependencies. Each run creates a fresh log directory.

The formal checks verify the stated Lean propositions. Comparing them with the paper requires reading mathematical definitions. Examples, historical remarks and every intermediate line of the text are outside the theorem inventory. The proof files were developed with AI assistance.
