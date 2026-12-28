# Verifying the Lean formalization

## Reproduce the checks

For the exact v1.0.1 sources, use the release archive or run `git checkout v1.0.1` in a clean clone. Run the following from the repository root on Linux with [elan](https://github.com/leanprover/elan), Git, Bash and [bubblewrap](https://github.com/containers/bubblewrap) installed. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.36.0, Mathlib v4.36.0 and the dependency revisions.

```bash
lake exe cache get
export PATH="$(lean --print-prefix)/bin:$PATH"
bash verify.sh --nanoda
bash checks/paranoid.sh
```

The cache download is optional if the dependencies have already been built. `bash verify.sh` alone runs the strict build and the Lean checks without Nanoda or bubblewrap. The verification tools add no dependencies to the proof library.

### What was checked

The [standard run](https://github.com/wrobelbla/Unconditional-Lean/actions/runs/51857729793) used the [v1.0.0 sources](https://github.com/wrobelbla/Unconditional-Lean/tree/v1.0.0). The [paranoid run](https://github.com/wrobelbla/Unconditional-Lean/actions/runs/52256141003) used [the same library and build configuration](https://github.com/wrobelbla/Unconditional-Lean/compare/v1.0.0...52863beb49caccbfce29ba4f3ea08f17d4a4f00b) with the extra verification files. Release v1.0.1 includes both sets of scripts. The Lean proof sources are unchanged from v1.0.0.

| Check | Scope and result |
|---|---|
| Strict build | `lake --wfail build` succeeded without warnings |
| Axiom audit | 2,749 theorem entries across 164 modules, including private and auxiliary theorems |
| Lean kernel replay | All project theorems replayed successfully |
| Standalone Nanoda | 64,425 declarations checked without errors |
| `lake check --paranoid` | All six checkers accepted the 59-target export and its dependencies |
| `lake comparator --paranoid` | The three statements matched and all six checkers accepted the solution |

The counts measure different things. The [59 export targets](checks/targets.txt) cover all [20 numbered results](README.md#correspondence-with-the-paper) as well as supporting statements. The export includes their transitive dependencies from this project, Mathlib and Lean. The module audit counts theorems in the project itself.

## Strict build, axiom audit and replay

[verify.sh](verify.sh) runs `lake --wfail build`, followed by three checks.

- [Statements.lean](checks/Statements.lean) verifies theorem signatures and prints their axiom dependencies, including the main statements and the equality of optimal constants.
- [Dependencies.lean](checks/Dependencies.lean) checks the transitive axiom dependencies of all project theorems, including private declarations. It rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](checks/Replay.lean) replays the project declarations in a fresh kernel environment containing only the external imports. It reads all parts of the compiled modules, including private proof terms, to check that no project theorem is omitted.

To inspect the statements and axiom report directly, run `lake env lean checks/Statements.lean`. The joint theorem has the following dependencies.

```text
'Unconditional.main' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The audit also excludes the earlier conditional reductions `Unconditional.paper_main` and `PilotLean.Check.originalRoute` from the dependencies of `Unconditional.main`.

With `--nanoda`, the script exports the [targets](checks/targets.txt) with `leanexport` and checks the resulting file with `nanoda_bin` and [nanoda.json](checks/nanoda.json). It prints the temporary directory containing the logs and proof export.

## Paranoid checks

The [script](checks/paranoid.sh) runs both checks by default. Each can also be run separately.

```bash
bash checks/paranoid.sh check
bash checks/paranoid.sh comparator
```

These commands need the Linux release binaries and a working `bwrap` with user namespaces. To test the sandbox, make sure `/run/user` exists and run

```bash
bwrap --ro-bind / / --dev /dev --proc /proc --tmpfs /run/user --unshare-all -- true
```

Both commands keep Lake's sandbox enabled. In Lean 4.36.0, `--paranoid` requests the default Lean kernel, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`. See [Lake's implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean).

### Proof export

The script first builds `Unconditional` with warnings treated as errors. It uses `leanexport` to export the 59 declarations in [targets.txt](checks/targets.txt), together with their dependencies and the primitive declarations required by Lake. It then runs `lake check --from-export … --paranoid`. This checks the exported terms and rejects axioms outside the standard three. The project-wide replay above separately covers all project theorems.

### Statement comparison

The [configuration](checks/comparator.json) names three declarations in [Unconditional.lean](Unconditional.lean).

- `Unconditional.theorem11 : Article.Theorem11`
- `Unconditional.theorem12 : Article.Theorem12`
- `Unconditional.main : Article.Theorem11 ∧ Article.Theorem12`

[Challenge.lean.in](checks/Challenge.lean.in) is a frozen copy of the [Mathlib-only definitions at v1.0.0](https://github.com/wrobelbla/Unconditional-Lean/blob/v1.0.0/Unconditional/Statement/Article.lean) with these three theorem statements. Each reference proof is intentionally `by sorry`. The template is compiled separately, and produced exactly three expected warnings in the linked run. It is never imported by the library or included in the solution export.

The script supplies the reference export with `--challenge-from-export`. Lake builds and exports the solution in its sandbox. `lake comparator` compares the theorem types and the definitions they use transitively, checks the permitted axioms and replays the solution with `--paranoid`. The [comparison code](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/Check/Compare.lean) checks the elaborated declarations.

This detects changes to the formal statements relative to the frozen version. The link to the paper still requires a mathematical reading of [the definitions](README.md#the-definitions-and-why-they-match-the-paper). In particular, the comparator does not read the paper or independently derive its statements.

## Reading the logs

All six checkers accepted the solution in both jobs. The [59-target log](https://github.com/wrobelbla/Unconditional-Lean/actions/runs/52256141003/job/161598570487) ends with the three permitted axioms. The [comparator log](https://github.com/wrobelbla/Unconditional-Lean/actions/runs/52256141003/job/161598570801) covers only the two main theorems and their conjunction.

The tools report counts using their own conventions. For example, Lean4Lean reported 62,194 declarations in the first job and 61,821 in the second. The 64,425 figure above is the count printed by standalone Nanoda. These figures are distinct from the number of theorems in the project.

## GitHub Actions

- [Verify Lean formalization](.github/workflows/verify.yml) runs `bash verify.sh --nanoda` on pushes to `main`, version tags, pull requests to `main` and manual dispatch.
- [Paranoid verification](.github/workflows/paranoid.yml) runs the two longer checks in parallel on pushes to `verification/paranoid` or by [manual dispatch](https://github.com/wrobelbla/Unconditional-Lean/actions/workflows/paranoid.yml). Choose the branch or tag containing the scripts.

Both workflows use read-only repository permissions and the pinned Lean toolchain.
