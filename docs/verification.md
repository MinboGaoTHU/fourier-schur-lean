# Reproducing the checks

[English overview](../README.md) · [中文概览](../README.zh.md) · [Paper index](correspondence.md) · [Recorded results](../verification/recorded/)

## Full verification

**[`bash reproduce.sh all`](../verification/recorded/All.log) passed on 2027-01-01 UTC with exit code 0.** This run used Lean 4.33.1 on macOS and covers the current names in all [29 topics](modules.md). The 530 proof modules and their reference counterparts use the same layout. [`build-sources.json`](../verification/build-sources.json) pins the base sources. [`index.json`](../verification/index.json) pins the paper inputs and the ordered target names in each batch.

The run reused Lake build artifacts for unchanged sources and started with an empty log directory. It recomputed the individual axiom reports, ran both kernel replays and invoked standalone Comparator for the paper and all 11 base batches. The UTC [transcript](../verification/recorded/All.log) starts with the integrity check on the input tree. Its file and link counts precede the addition of the transcript and the documentation update. The [release manifest](../MANIFEST.sha256) covers the final files.

### Smaller independent check

Run `bash reproduce.sh sample` for a smaller build. It uses 11 proof modules, their 11 matched references and eight vendor modules, including the proofs of the rational rank bound, coset circuits and the Hermite basis construction. The [sample log](../verification/recorded/Sample.log) reports the Comparator library checks and kernel replay. The sample uses the same axiom policy as the full library.

## Which result does each check cover?

The base library and the paper entry point are checked separately. [`Solution.lean`](../Solution.lean) imports all 530 proof modules. [`QFT.lean`](../QFT.lean) imports the branch ending at `FourierSchur.MainResults.Theorem` and adds `FourierSchur.Paper.theorem_1_1`. It gives the real tolerance interval in the 50-page manuscript while retaining the uniform theorem.

| Scope | Procedure | Record |
| --- | --- | --- |
| Base sources | 530 pairs of modules, two roots and eight vendor files, each matched by SHA-256 | [1,070 inputs](../verification/build-sources.json) |
| Base statement comparison | Comparator as a library, including the 27,898-entry endpoint list and the 457-entry obstruction list, then the whole 45,614-entry list | [Replay log](../verification/recorded/Replay.log) |
| Base module replay | Replay 113,073 declarations in 539 solution-side modules over Lean and Mathlib | [Replay log](../verification/recorded/Replay.log) |
| Base dependency replay | Start with an empty Lean environment and replay 178,004 declarations in the dependency closure | [Closed kernel log](../verification/recorded/ClosedKernel.log) |
| Base standalone checks | Export both sides with lean4export, compare statements and run Lean's default kernel in 11 batches | [Kernel results](../verification/recorded/BaseCLI.log) and [counts and digests](../verification/recorded/results.json) |
| Base axiom reports | Traverse each of the 45,614 target proofs | [Recorded output](../verification/recorded/PerTarget.log) and [per-target masks](../verification/targets.tsv) |
| Theorem 1.1 | Inspect the statement and check the axioms of the theorem and its two base entry points | [Quick log](../verification/recorded/Quick.log) |
| Paper standalone check | Compare the new theorem and 11 base targets against the separate reference tree | [Configuration](../verification/paper.json) and [run summary](../verification/recorded/Paper.log) |

The 11 base batches have **45,614 distinct targets** and **50,569 checks** including repeats. Each target is assigned to one primary batch. Dependencies needed to compare statements can occur in more than one batch. The paper check adds **one** distinct target, bringing the union to **45,615**. The two base replay counts apply only to the base library.

[`results.json`](../verification/recorded/results.json) lists the run times, counts and SHA-256 digests of the checked inputs, per-target report, batch configurations, original CLI logs and tool binaries. The repository includes compact CLI excerpts. The original CLI logs contain local paths, and binary digests can vary across platforms.

## Prerequisites

For `integrity` use Bash and Python 3.9 or newer. For the Lean checks also install Git and [elan](https://github.com/leanprover/elan). The first build fetches dependencies and the Mathlib cache. [Lean 4.33.1](../lean-toolchain) and [the Lake manifest](../lake-manifest.json) fix the versions. Leave room for the toolchain, Mathlib, generated modules and temporary exports. The full checks can take hours. Run one heavy check at a time on a memory-constrained machine.

Run commands from the repository root. For an offline check or a first Lean build, use

```bash
bash reproduce.sh integrity
bash reproduce.sh quick
```

`integrity` validates [the release manifest](../MANIFEST.sha256), the base hashes, proof and reference imports, the paper statement, theorem locations, axiom masks, batch membership and paper links. It does not execute Lean. `quick` builds the imports of `QFT` and runs [`Quick.lean`](../verification/Quick.lean). A first build of this dependency tree is substantial. Later runs reuse Lake's cache.

If a Mathlib download was interrupted, run `lake exe cache get` again. Build and CLI logs are stored under `.lake/qft/`. Frozen references generate expected `sorry` warnings during their build. For a progress view during the independent paper check, use `tail -f .lake/qft/paper.log` in another terminal. The exporter can spend several minutes without printing a line.

### Comparator and process isolation

The repository includes [Comparator and lean4export](../tools/PROVENANCE.md). The standalone commands use Lean's default kernel. The optional Nanoda checker is disabled. For process isolation on Linux, install [Landrun](https://github.com/Zouuup/landrun) on `PATH` or set `COMPARATOR_LANDRUN` to its executable.

**Use only trusted code without isolation.** On macOS without Landrun, [the runner](../verification/cli.sh) uses Comparator's bundled `fake-landrun.sh`. It runs the commands directly and provides no process isolation. The recorded full run used this mode. On Linux without Landrun, an explicit `QFT_TRUST_LOCAL=1` enables the same mode. This setting is also used in the manual GitHub workflow for a trusted revision. Never run untrusted changes this way.

```bash
bash reproduce.sh paper
bash reproduce.sh axioms
bash reproduce.sh replay
bash reproduce.sh closed
bash reproduce.sh cli 1
```

Use `bash reproduce.sh cli` for all 11 batches or `bash reproduce.sh all` for the complete sequence including the paper theorem. `bash reproduce.sh obstruction` runs a separate standalone check of [the strict SU obstruction](../FourierSchur/Synthesis/PhaseObstruction.lean#L229) already included in the base library.

[Source integrity](../.github/workflows/integrity.yml) runs on pushes and pull requests. [Lean verification](../.github/workflows/lean.yml) is manually dispatched. Use a suitably provisioned local machine if a hosted runner reaches its memory, disk or time limit.

## Reading the records

- [`verification/paper.tsv`](../verification/paper.tsv) has one row per numbered paper item. `entry` is the main declaration and `related` lists the supporting results. Definition rows point to theorems using the definition. [Supporting results](support.md) include material outside the numbered list. The PDF ends with Appendix I.
- [`verification/targets.tsv`](../verification/targets.tsv) gives each base target's fully qualified name, module, line, primary batch, additional batches and axiom mask. For example, `MainResults/Theorem` refers to `FourierSchur/MainResults/Theorem.lean`. For the paper theorem, see [`QFT.lean`](../QFT.lean#L17).
- The three mask bits are `propext`, `Quot.sound` and `Classical.choice` in that order. The counts are 45,241, 44,588 and 42,466. A total of 315 base targets have mask `000`. [`PerTarget.lean`](../verification/PerTarget.lean) fails on an unlisted axiom and writes `per-target.tsv` for comparison.
- `python3 verification/verify.py batch 3` writes the third configuration to `.lake/qft/part-003.json`. Primary names retain file order. Additional names follow in sorted order. The current digest in [`index.json`](../verification/index.json) covers the ordered UTF-8 names, one per line with a final newline.
- [`Replay.lean`](../verification/Replay.lean) reads the two base environments independently, compares declarations, checks axioms and replays local proof declarations. [`ClosedKernel.lean`](../verification/ClosedKernel.lean) follows type and value dependencies from the base target list. It rejects unsafe or partial dependencies and disallowed axioms before replay.

### Correction to the axiom records

The [three batch 9 lemmas](../FourierSchur/Recursion/TreeStart.lean#L287-L300) in `FourierSchur.RecursiveCompiler.Tree` use all three permitted axioms. Repeated traversals returned `111` for `row_bill` (previously `100`), `perm_tensor` and `perm_cost` (both previously `110`). The target table and aggregate counts now agree with the [per-target check](../verification/recorded/PerTarget.log). The Lean proofs, permitted axioms and exact comparison of every mask are unchanged.

## Trust boundary

[`Challenge.lean`](../Challenge.lean) and [`QFTChallenge.lean`](../QFTChallenge.lean) are statement references. They intentionally contain or import `sorry` proofs. Both sides share the vendor code and the same Mathlib pin. The proof side never imports the reference modules. The allowed axioms are listed explicitly in [the base configuration](../verification/comparator.json) and [the paper configuration](../verification/paper.json).

Comparator checks Lean declarations against specified Lean statements. The [correspondence table](correspondence.md) supports a separate mathematical review of how those statements express the manuscript. In particular, the formalization uses $\omega\le 9/4$ for the numerical corollaries, and A.6 includes efficient access to the fixed gate library.
