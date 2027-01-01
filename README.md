# Quantum Fourier Transform over Symmetric Groups via Matrix Multiplication

English · [中文](README.zh.md)

[Paper (50 pages)](docs/QFT.pdf) · [Paper–Lean correspondence](docs/correspondence.md) · [Proofs by number](docs/proofs.md) · [Modules by topic](docs/modules.md) · [Verification guide](docs/verification.md)

This Lean 4 formalization proves gate bounds for the quantum Fourier transform over the symmetric group and for the quantum Schur transform. The main result connects both bounds to the exponent of matrix multiplication over the rationals. **Start with [Theorem 1.1 in Lean](QFT.lean#L17-L22)** or jump to any of the [82 numbered items](docs/correspondence.md) in the paper.

## Theorem 1.1

Fix $\tau>\omega$, where [$\omega$ is the rational matrix multiplication exponent](FourierSchur/Foundations/MatrixMultiplication.lean#L530-L539). For $n,d\ge 2$, $w\ge 1$ and $0<\varepsilon<1$, the four tasks on [pages 1–2](docs/QFT.pdf#page=1) have the following gate bounds. Each row suppresses a common factor $C\log^c(2n/\varepsilon)$ with $C,c>0$ depending on $\tau$.

| Transform | Gate bound up to the common factor | Lean task |
| --- | --- | --- |
| QFT over $S_n$ in Young's orthogonal basis | $n^{\tau/2}$ | [`full`](FourierSchur/Foundations/GateBounds.lean#L584) |
| QFT with at most $w$ columns in the Fourier support | $n\min(w,\sqrt n)^{\tau-2}$ | [`narrow`](FourierSchur/Foundations/GateBounds.lean#L586-L587) |
| QFT with at most $w$ rows in the Fourier support | $n\min(w,\sqrt n)^{\tau-2}$ | [`short`](FourierSchur/Foundations/GateBounds.lean#L589-L590) |
| Schur transform in the Gelfand–Tsetlin basis | $n\lceil\log_2 d\rceil+n\min(d,\sqrt n)^{\tau-2}$ | [`schur`](FourierSchur/Foundations/GateBounds.lean#L592-L596) |

[`Task.both`](FourierSchur/Foundations/GateBounds.lean#L545-L549) bounds the error for the circuit and its adjoint on valid unit inputs, including the workspace. The four bounds appear together in [`Bounds`](FourierSchur/Foundations/GateBounds.lean#L638-L642). [Lemma 8.3](FourierSchur/MatrixMultiplication/RationalRank.lean#L326-L334) proves the upper bound $\omega\le 9/4$. This gives the [numerical exponents](FourierSchur/MainResults/Theorem.lean#L914-L930) $9/8+\eta$ and $1/4+\eta$ for every $\eta>0$.

### How to follow the proof

1. [`Main.data` and `Main.Theorem_1_1`](FourierSchur/MainResults/TransformDefinitions.lean#L1069-L1077) fix the representations and encodings. [`Uniform.statement`](FourierSchur/Uniformity/GeneratedCircuits.lean#L2280-L2300) requires uniform generation of the circuits and their adjoints with an integer reciprocal accuracy parameter.
2. [`Main.theorem_1_1`](FourierSchur/MainResults/Theorem.lean#L887-L894) proves that statement. The proof chooses an intermediate exponent and applies [`dyadic_gap` and `ascend`](FourierSchur/MainResults/Theorem.lean#L837-L876).
3. [`Main.paper_instances`](FourierSchur/MainResults/Theorem.lean#L910-L912) gives real tolerances up to $1/10$. [`Paper.theorem_1_1`](QFT.lean#L17) keeps the uniform theorem and derives the full interval $0<\varepsilon<1$ by requesting $\varepsilon/10$ and enlarging the constant.

Other starting points include [Lemma 6.1 on the Hecke basis change](FourierSchur/Hecke/BasisChange.lean#L3382-L3386), its [shared device](FourierSchur/Hecke/BasisChange.lean#L3434), and [Lemma A.6 on finite gate synthesis](FourierSchur/Synthesis/UniformSynthesis.lean#L3389-L3392). A.6 includes [efficient computation of the fixed library gates](FourierSchur/Synthesis/EffectiveLibrary.lean#L1075-L1081) and uses [one additional qubit](FourierSchur/Synthesis/EffectiveLibrary.lean#L1109-L1127). [Corollary I.2](FourierSchur/CollectiveSwaps/GateBounds.lean#L18-L25) takes the paper's swap simulation hypothesis. Theorem 1.1 has no such hypothesis.

## Check the proof

**Full verification passed on 2027-01-01 UTC with Lean 4.33.1.** [`bash reproduce.sh all`](verification/recorded/All.log) exited with code 0. Comparator checked **45,615 distinct targets** across the [base library](verification/recorded/BaseCLI.log) and the [paper entry point](verification/recorded/Paper.log), including Theorem 1.1. All 45,614 individual base axiom reports matched. Both [module replay](verification/recorded/Replay.log) and [replay from an empty environment](verification/recorded/ClosedKernel.log) passed.

Install [elan](https://github.com/leanprover/elan), Git, Bash and Python 3.9 or later. The toolchain and [Mathlib revision](lake-manifest.json#L6-L14) are pinned. The first Lean run needs network access and can take considerable time. The offline check only needs Bash and Python.

```bash
bash reproduce.sh integrity
bash reproduce.sh sample
bash reproduce.sh quick
```

`integrity` checks the source manifest and indices. `sample` builds and checks 1,470 targets, including Lemma 8.3, without compiling the entire proof of Theorem 1.1. `quick` builds the main theorem, displays its statement and checks its axiom dependencies. To inspect it directly in Lean, use

```lean
import QFT

#check FourierSchur.Paper.theorem_1_1
#print axioms FourierSchur.Paper.theorem_1_1
```

| Further check | Command |
| --- | --- |
| Standalone Comparator for Theorem 1.1 and its supporting statements | `bash reproduce.sh paper` |
| Recompute individual axiom reports for the base library | `bash reproduce.sh axioms` |
| Compare both base trees and replay the solution modules | `bash reproduce.sh replay` |
| Replay the base dependency closure from an empty environment | `bash reproduce.sh closed` |
| Run the 11 standalone base batches | `bash reproduce.sh cli` |
| Run the full checks in sequence | `bash reproduce.sh all` |

Read the [system requirements and isolation notes](docs/verification.md) before running Comparator. The [results](verification/recorded/results.json) cover 530 proof modules in [29 topics](docs/modules.md). The [paper configuration](verification/paper.json) adds one theorem and rechecks 11 base targets. [`Reference/`](Reference/) and [`QFTChallenge.lean`](QFTChallenge.lean) contain intentional `sorry` placeholders for statement comparison. The proof modules do not import these references.

## Navigate the repository

- [Paper index](docs/correspondence.md) links 69 results, 10 algorithms and 3 definitions to Lean. The [detailed index](docs/proofs.md) and [supporting results](docs/support.md) give the associated lemmas. The [machine-readable map](verification/paper.tsv) uses full declaration names.
- [`QFT.lean`](QFT.lean) imports the main theorem. [`Solution.lean`](Solution.lean) imports every base proof in [`FourierSchur/`](FourierSchur/). Use [`targets.tsv`](verification/targets.tsv) to locate any named base declaration by file and line.
- [`verification/`](verification/) contains the checkers, configurations and recorded results. [`tools/`](tools/PROVENANCE.md) contains the pinned verification tools. [`Vendor/`](Vendor/README.md) contains the polynomial packing proof used for Lemma 8.3.

## License

The [MIT license](LICENSE) covers original code and documentation only. The paper is excluded. See [third-party notices](THIRD_PARTY_NOTICES.md) for the vendored sources.
