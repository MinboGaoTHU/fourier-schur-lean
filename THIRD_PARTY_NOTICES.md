# Source and license notices

The [MIT license](LICENSE) covers the original code and documentation in this project. The following material is excluded from that grant.

| Material | Origin | Terms |
| --- | --- | --- |
| [Manuscript](docs/QFT.pdf) | *Quantum Fourier Transform over Symmetric Groups via Matrix Multiplication*, 50-page version | The authors retain their rights. This repository grants no license to the paper. |
| [Polynomial packing proofs](Vendor/README.md) | Adapted from [CslibFrontier](https://github.com/cslib-community/cslib-frontier/tree/ecb640a3bf8e210e62b3006eada19b56d81df349) | [Apache 2.0](Vendor/LICENSE) and [NOTICE](Vendor/NOTICE) |
| [Comparator](tools/comparator/) | [leanprover/comparator](https://github.com/leanprover/comparator/tree/3927ad383f208ae977c340a91c48ac9b497d2097) | [Apache 2.0](tools/comparator/LICENSE) |
| [lean4export](tools/lean4export/) | [leanprover/lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) | [Apache 2.0](tools/lean4export/LICENSE) |

See the [vendor notes](Vendor/README.md) and [tool provenance](tools/PROVENANCE.md) for local changes. Lake downloads [Mathlib and its dependencies](lake-manifest.json) at build time. Their respective licenses apply.
