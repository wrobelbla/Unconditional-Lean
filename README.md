# Dimension-free bounds for Hardy–Littlewood maximal functions over unconditional convex bodies

A Lean 4 formalization of [arXiv:2612.25621](https://arxiv.org/abs/2612.25621) by
**Mariusz Mirek, Jakub Niksiński, Tomasz Z. Szarek and Błażej Wróbel**.
It covers all 20 numbered results across the two manuscript versions.

Lean formalization curated by Błażej Wróbel with substantial AI assistance.

## Main results

For a probability measure $\mu$ on $\mathbb R^d$, put

$$
M_\mu f(x)=\sup_{t>0}\left|\int_{\mathbb R^d} f(x-ty)\,d\mu(y)\right|.
$$

For each $1<p<\infty$ there is a finite $C_p$ such that

$$
\lVert M_\mu f\rVert_{L^p(\mathbb R^d)}
\le C_p \lVert f\rVert_{L^p(\mathbb R^d)}
$$

for every $d\ge 1$ and every complex-valued $f\in L^p(\mathbb R^d)$ in the following two cases.

* **Theorem 1.1.** $\mu$ is the uniform probability measure on an unconditional convex body $G$. In this case the average is $|G|^{-1}\int_G f(x-ty)\,dy$.
* **Theorem 1.2.** $\mu$ is any unconditional log-concave probability measure, including those supported on proper subspaces.

The constant is independent of $d$ and $\mu$. The optimal uniform constants in the two theorems coincide, as proved in [`PaperCheck.sharpEquality`](Unconditional/Statement/Section123.lean#L89).

The [entry point](Unconditional.lean) gives both theorems separately and together.

```lean
Unconditional.theorem11 : Article.Theorem11
Unconditional.theorem12 : Article.Theorem12
Unconditional.main : Article.Theorem11 ∧ Article.Theorem12
```

## The definitions and why they match the paper

[Article.lean](Unconditional/Statement/Article.lean) states both theorems using only Mathlib imports. The definitions can be read independently of the proof.

**Coordinates and signs.** `Article.X d` is `Fin d → ℝ` with product Lebesgue measure. Unconditionality means invariance under every map $x_i\mapsto\varepsilon_i x_i$, where each $\varepsilon_i$ is independently $1$ or $-1$. There is no permutation symmetry assumption. `Article.CB` requires $G$ to be compact and convex with nonempty interior and invariant under these sign changes.

**Log-concavity.** `Article.LM` requires a sign-invariant probability measure satisfying

$$
\mu((1-\theta)A+\theta B)\ge \mu(A)^{1-\theta}\mu(B)^\theta
$$

for nonempty compact sets $A,B$ and $0<\theta<1$. This formulation allows singular measures. [Compare.lean](Unconditional/Statement/Compare.lean) proves that the two classes in the statements agree exactly with those used in the proof.

**All radii and representatives.** Both maximal operators take the supremum over all positive real $t$. For a singular $\mu$, changing $f$ on a Lebesgue null set can affect an individual average at an [exceptional point](Unconditional/Statement/ExceptionalPoint.lean). For fixed $\mu$ and $f\in L^p$, [`PaperCheck.integrals12`](Unconditional/Statement/PaperCheck.lean#L51) proves that for almost every $x$ the integrals exist **simultaneously for all** $t>0$. By [`PaperCheck.congr12`](Unconditional/Statement/PaperCheck.lean#L63), equivalent representatives give equal maximal functions almost everywhere.

**The uniform bound.** `Article.opNorm` takes the supremum of the output $L^p$ norm over the unit ball of the complex $L^p$ space. This definition applies to nonlinear operators. `Article.bodies` and `Article.laws` then take the supremum over all positive dimensions and all admissible bodies or measures. For each fixed $p>1$ and $C>0$, [`PaperCheck.fixed11` and `PaperCheck.fixed12`](Unconditional/Statement/PaperCheck.lean#L19-L27) prove equivalence with the displayed inequality for that same $C$.

## Building and checking

Version 1.0.1 includes the verification scripts and the unchanged proofs from v1.0.0. It uses Lean 4.36.0 and Mathlib v4.36.0. With [elan](https://github.com/leanprover/elan), Git and Bash installed, run

```bash
git clone https://github.com/wrobelbla/Unconditional-Lean.git
cd Unconditional-Lean
lake exe cache get
lake --wfail build
lake env lean checks/Statements.lean
```

The last command prints the definitions, theorem types and axiom dependencies. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. No theorem in the library uses `sorry`.

**Verification.** [The standard checks](https://github.com/wrobelbla/Unconditional-Lean/actions/runs/51857729793) cover all 164 project modules and a separate Nanoda replay. [Both paranoid checks](https://github.com/wrobelbla/Unconditional-Lean/actions/runs/52256141003) passed. `lake check --paranoid` checked 59 targets and their dependencies. `lake comparator --paranoid` compared the two main theorems and their conjunction with a [separate, frozen statement template](checks/Challenge.lean.in). All six checkers accepted both exports.

See [VERIFICATION.md](VERIFICATION.md) for the commands, the scope of each check and the role of the reference template.

## Correspondence with the paper

The first two columns give the numbering in the first manuscript and in the version that includes the Prékopa–Leindler inequality (PL). Each row links to the corresponding Lean statement. The count excludes unnumbered remarks and examples.

| v1 | With PL | Lean declaration | Scope |
|---|---|---|---|
| 1.1 | 1.1 | [`Unconditional.theorem11`](Unconditional.lean#L16) | Uniform probability on unconditional convex bodies |
| 1.2 | 1.2 | [`Unconditional.theorem12`](Unconditional.lean#L17) | Unconditional log-concave probability measures |
| 2.1 | 2.1 | [`Unconditional.Diagonal.lemma21`](Unconditional/Supplement/GeneralKhintchine.lean#L83) | Countable diagonal estimate on a measure space |
| — | 2.2 | [`PaperCheck.prekopaLeindler`](Unconditional/Supplement/Prekopa.lean#L209) | Prékopa–Leindler inequality |
| 2.2 | 2.3 | [`PaperCheck.prop22`](Unconditional/Statement/Section123.lean#L117) | Small rectangles and joint tails |
| 2.3 | 2.4 | [`PaperCheck.prop23`](Unconditional/Statement/Section123.lean#L122) | Square functions for products of heat operators |
| 3.1 | 3.1 | [`PilotLean.Check.fourier`](Unconditional/Proofs/MainResults.lean#L23) | Exponential decay with prefactor one |
| 3.2 | 3.2 | [`PaperCheck.prop32`](Unconditional/Statement/Section123.lean#L128) | Bounded coordinates on any subset |
| 3.3 | 3.3 | [`PaperCheck.prop33`](Unconditional/Statement/Section123.lean#L152) | Inverse-frequency product estimate |
| 4.1 | 4.1 | [`Paper45.lemma41`](Unconditional/Statement/Section45.lean#L16) | Hilbert space bound including zero step |
| 4.2 | 4.2 | [`Paper45.lemma42`](Unconditional/Statement/Section45.lean#L52) | Square-root heat multiplier |
| 4.3 | 4.3 | [`Paper45.theorem43`](Unconditional/Statement/Section45.lean#L58) | First part of the splitting |
| 5.1 | 5.1 | [`Paper45.theorem51`](Unconditional/Statement/Section45.lean#L59) | Boundary square function for all $1<q<\infty$ |
| 5.2 | 5.2 | [`Paper45.lemma52`](Unconditional/Statement/Section45.lean#L65) | Short sections and inverse moments |
| 5.3 | 5.3 | [`Paper45.lemma53`](Unconditional/Statement/Section45.lean#L270) | Almost everywhere estimate on arbitrary $L^r$ data |
| 5.4 | 5.4 | [`Paper45.lemma54`](Unconditional/Statement/Section45.lean#L77) | Bourgain's double sum for any coordinate subset |
| 5.5 | 5.5 | [`Paper45.corollary55_smoothing`](Unconditional/Statement/Section45.lean#L79), [`Paper45.corollary55`](Unconditional/Statement/Section45.lean#L420), [`Paper45.corollary55_heat`](Unconditional/Statement/Section45.lean#L83) | All three estimates, including the one without Gaussian smoothing |
| 5.6 | 5.6 | [`Paper45.lemma56`](Unconditional/Statement/Section45.lean#L89) | Short sections with common scalar input |
| 6.1 | 6.1 | [`PaperCheck.Six.lemma61`](Unconditional/Statement/Section6.lean#L55) | Both column estimates with the scalar norm at $q$ |
| 6.2 | 6.2 | [`PaperCheck.Six.corollary62`](Unconditional/Statement/Section6.lean#L109) | Second estimate and subpower growth |

The almost-everywhere version of Prékopa–Leindler is [`PaperCheck.prekopaLeindler_ae`](Unconditional/Supplement/Essential.lean#L194). The variants [`PaperCheck.PL.extended`](Unconditional/Supplement/Prekopa.lean#L184) and [`PaperCheck.PL.essential`](Unconditional/Supplement/Essential.lean#L159) allow infinite integrals. See also [`PaperCheck.PL.brunnMinkowski`](Unconditional/Supplement/Consequences.lean#L15), [`PaperCheck.PL.marginal`](Unconditional/Supplement/Consequences.lean#L43) and [`PaperCheck.PL.convolution`](Unconditional/Supplement/Convolution.lean#L12). The last two use extended nonnegative integrals, and the marginal theorem assumes measurable sections.

The repository also includes the coordinate-projection bounds for isotropic bodies $1/\sqrt{6}\le |G_i|\le \sqrt{\pi e}$ used in Section 5 ([`Paper45.projection_lower`](Unconditional/Supplement/ProjectionBound.lean#L27) and [`Paper45.projection_upper`](Unconditional/Supplement/ProjectionBound.lean#L150)), and the subpower growth bound for every $p>1$ ([`PaperCheck.Six.orderOne`](Unconditional/Statement/Section6.lean#L142)).

## Reading the proof

The library uses the Lean module system throughout. Import `Unconditional` for the public interface. The proof is assembled in [MainResults.lean](Unconditional/Proofs/MainResults.lean). The numbered results can be found through [Sections 1–3](Unconditional/Statement/Section123.lean), [Sections 4–5](Unconditional/Statement/Section45.lean) and [Section 6](Unconditional/Statement/Section6.lean). Many auxiliary lemmas retain the namespace `PilotLean`.

Some arguments follow alternative routes. [HeatMultiplier.lean](Unconditional/Proofs/HeatMultiplier.lean) proves the specific multiplier estimate needed in the proof, and [Globalization.lean](Unconditional/Proofs/Globalization.lean) gives a direct argument for the global estimates.

## Citation

Please cite [the article](https://arxiv.org/abs/2612.25621) for the mathematical results and acknowledge this repository if you use the formalization. See [CITATION.cff](CITATION.cff) for citation metadata.

<details>
<summary>BibTeX</summary>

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

</details>

## License

The Lean formalization is licensed under the [Apache License, Version 2.0](LICENSE). The article and third-party dependencies retain their own licenses.
