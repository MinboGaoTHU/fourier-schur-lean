# Paper–Lean correspondence

[English](correspondence.md) · [中文](correspondence.zh.md) · [PDF](QFT.pdf) · [TSV](../verification/paper.tsv)

In manuscript order. Select a number for the PDF page, a name for the Lean proof, or the last column for supporting results. Definition rows point to results using those definitions.

## Section 1

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Theorem 1.1](QFT.pdf#page=1) | Gate bounds | [`theorem_1_1`](../QFT.lean#L17) | [17](proofs.md#1-1) |

## Section 2

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Definition 2.1](QFT.pdf#page=2) | Circuit model | [`implements_iff_opNorm`](../FourierSchur/Foundations/CircuitModel.lean#L197) | [21](proofs.md#2-1) |

## Section 3

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma 3.1](QFT.pdf#page=4) | Schur-to-Fourier reduction | [`lemma_3_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1089) | [3](proofs.md#3-1) |
| [Proposition 3.2](QFT.pdf#page=4) | Fourier reduction | [`proposition_3_2`](../FourierSchur/Recursion/MarketExactSwap.lean#L180) | [3](proofs.md#3-2) |
| [Lemma 3.3](QFT.pdf#page=4) | Tensor-power reduction | [`lemma_3_3`](../FourierSchur/Interactions/PriceChecked.lean#L513) | [6](proofs.md#3-3) |

## Section 4

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma 4.1](QFT.pdf#page=6) | Coset embedding | [`lemma_4_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1211) | [7](proofs.md#4-1) |
| [Theorem 4.2](QFT.pdf#page=6) | Refinement preparation and decoding | [`theorem_4_2`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3115) | [5](proofs.md#4-2) |
| [Algorithm 4.1](QFT.pdf#page=6) | Full Schur transform | [`algorithm_4_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1096) | [4](proofs.md#alg4-1) |
| [Algorithm 4.2](QFT.pdf#page=7) | Positive refinement preparation | [`algorithm_4_2_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L340) | [5](proofs.md#alg4-2) |
| [Lemma 4.3](QFT.pdf#page=8) | Uniform orders | [`uniform_orders`](../FourierSchur/SchurTransform/LabelConversion.lean#L2226) | [4](proofs.md#4-3) |
| [Lemma 4.4](QFT.pdf#page=8) | Uniform multiset shuffles | [`shuffle`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L2035) | [5](proofs.md#4-4) |
| [Lemma 4.5](QFT.pdf#page=9) | Conversion of Schur labels | [`physical`](../FourierSchur/SchurTransform/LabelConversion.lean#L1867) | [7](proofs.md#4-5) |

## Section 5

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Definition 5.1](QFT.pdf#page=9) | Paired-word encodings | [`paired_gram`](../FourierSchur/Foundations/Encodings.lean#L481) | [9](proofs.md#5-1) |
| [Lemma 5.2](QFT.pdf#page=10) | Encoding a rectangle | [`encode`](../FourierSchur/RowOperations/RowCutBound.lean#L371) | [3](proofs.md#5-2) |
| [Lemma 5.3](QFT.pdf#page=10) | Permutation encoding | [`lemma_5_3`](../FourierSchur/Recursion/WheelFold.lean#L450) | [1](proofs.md#5-3) |
| [Lemma 5.4](QFT.pdf#page=10) | Tableau transposition | [`lemma_5_4`](../FourierSchur/RepresentationTheory/TableauTransposition.lean#L191) | [2](proofs.md#5-4) |
| [Lemma 5.5](QFT.pdf#page=10) | Appending lower rows | [`lemma_5_5`](../FourierSchur/RowOperations/AppendLowerRows.lean#L484) | [1](proofs.md#5-5) |
| [Algorithm 5.1](QFT.pdf#page=11) | Compilation of the inverse QFT | [`algorithm_5_1`](../FourierSchur/Fourier/InverseCompilation.lean#L181) | [1](proofs.md#alg5-1) |
| [Algorithm 5.2](QFT.pdf#page=12) | Appending lower rows | [`algorithm_5_2`](../FourierSchur/RowOperations/AppendLowerRows.lean#L492) | [1](proofs.md#alg5-2) |
| [Lemma 5.6](QFT.pdf#page=13) | Row-cut estimate | [`lemma_5_6`](../FourierSchur/RowOperations/RowCutBound.lean#L2860) | [3](proofs.md#5-6) |
| [Algorithm 5.3](QFT.pdf#page=14) | Permutation encoding | [`algorithm_5_3`](../FourierSchur/Recursion/RelayTick.lean#L563) | [1](proofs.md#alg5-3) |

## Section 6

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma 6.1](QFT.pdf#page=14) | Hecke basis change | [`lemma_6_1`](../FourierSchur/Hecke/BasisChange.lean#L3382) | [4](proofs.md#6-1) |
| [Definition 6.2](QFT.pdf#page=15) | Regularized connection operators | [`compensated_endpoint`](../FourierSchur/Interactions/CollectiveOperators.lean#L2077) | [4](proofs.md#6-2) |
| [Lemma 6.3](QFT.pdf#page=15) | Basis transformation up to phases | [`lemma_6_3`](../FourierSchur/Hecke/PhaseCorrection.lean#L212) | [2](proofs.md#6-3) |
| [Lemma 6.4](QFT.pdf#page=16) | Phase correction | [`lemma_6_4`](../FourierSchur/Hecke/PhaseCorrection.lean#L246) | [5](proofs.md#6-4) |

## Section 7

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Proposition 7.1](QFT.pdf#page=16) | Collective interactions from tensor powers | [`proposition_7_1`](../FourierSchur/Interactions/CollectiveSimulation.lean#L1073) | [5](proofs.md#7-1) |
| [Lemma 7.2](QFT.pdf#page=18) | Degree-four commutator identity | [`lemma_7_2`](../FourierSchur/Interactions/CommutatorIdentity.lean#L643) | [8](proofs.md#7-2) |
| [Lemma 7.3](QFT.pdf#page=18) | Approximate unitary designs | [`lemma_7_3`](../FourierSchur/Interactions/ApproximateDesigns.lean#L3160) | [3](proofs.md#7-3) |
| [Lemma 7.4](QFT.pdf#page=19) | Moments along short pulse sequences | [`lemma_7_4`](../FourierSchur/HarmonicAnalysis/HaarFinalTraceGroup.lean#L1038) | [4](proofs.md#7-4) |
| [Algorithm 7.1](QFT.pdf#page=19) | Simulation on the padded alphabet | [`dense_real_reference`](../FourierSchur/PulseCircuits/SparseCapSeedTimeRequest.lean#L1159) | [3](proofs.md#alg7-1) |
| [Algorithm 7.2](QFT.pdf#page=20) | Pulse on separate groups | [`algorithm7_2_at`](../FourierSchur/PulseGeneration/BookFineUniversal.lean#L1235) | [8](proofs.md#alg7-2) |

## Section 8

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma 8.1](QFT.pdf#page=21) | Polynomial action | [`occupation_isometry`](../FourierSchur/Discretization/GridCutoffKernel.lean#L422) | [6](proofs.md#8-1) |
| [Lemma 8.2](QFT.pdf#page=21) | Reversible matrix products | [`fresh_result`](../FourierSchur/Synthesis/EffectiveLibrary.lean#L1035) | [2](proofs.md#8-2) |
| [Algorithm 8.1](QFT.pdf#page=21) | Matrix-controlled tensor-power unitary | [`shear`](../FourierSchur/TensorPowers/ControlledTransform.lean#L2200) | [8](proofs.md#alg8-1) |
| [Lemma 8.3](QFT.pdf#page=22) | Exact rational identity | [`nine_quarters`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L328) | [4](proofs.md#8-3) |

## Appendix A

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma A.1](QFT.pdf#page=22) | Reversible evaluation | [`reversible`](../FourierSchur/Uniformity/ReversibleEvaluation.lean#L546) | [2](proofs.md#a-1) |
| [Lemma A.2](QFT.pdf#page=22) | Elementary functions | [`lemma_A_2`](../FourierSchur/RowOperations/RowCutBound.lean#L104) | [11](proofs.md#a-2) |
| [Lemma A.3](QFT.pdf#page=22) | Controlled elementary gates | [`controlled_exact`](../FourierSchur/Synthesis/DenseLibrary.lean#L1736) | [3](proofs.md#a-3) |
| [Lemma A.4](QFT.pdf#page=22) | Sorting networks | [`sorting_network`](../FourierSchur/RepresentationTheory/CharacterIsomorphism.lean#L611) | [2](proofs.md#a-4) |
| [Lemma A.5](QFT.pdf#page=22) | Reversible routing | [`physical`](../FourierSchur/ExteriorPowers/MomentEstimates.lean#L3088) | [15](proofs.md#a-5) |
| [Lemma A.6](QFT.pdf#page=23) | Finite gate synthesis | [`lemma_A_6`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3389) | [3](proofs.md#a-6) |
| [Lemma A.7](QFT.pdf#page=23) | Symmetric-group QFT | [`lemma_A_7`](../FourierSchur/ExteriorPowers/WireOperations.lean#L1699) | [5](proofs.md#a-7) |
| [Lemma A.8](QFT.pdf#page=23) | Binary QFT | [`binary_qft`](../FourierSchur/Fourier/BinaryTransform.lean#L587) | [2](proofs.md#a-8) |
| [Lemma A.9](QFT.pdf#page=23) | Amplitude amplification | [`amplitude_amplification`](../FourierSchur/Foundations/ErrorBounds.lean#L288) | [3](proofs.md#a-9) |
| [Lemma A.10](QFT.pdf#page=23) | Continuous Fourier transform | [`radianUnitary_eq`](../FourierSchur/Foundations/ErrorBounds.lean#L407) | [4](proofs.md#a-10) |
| [Lemma A.11](QFT.pdf#page=24) | Induced channel error | [`induced_channel_error`](../FourierSchur/QueryCircuits/QueryKeyBase.lean#L1246) | [1](proofs.md#a-11) |

## Appendix B

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma B.1](QFT.pdf#page=24) | Young’s orthogonal form | [`lemma_B_1`](../FourierSchur/Foundations/GateBounds.lean#L1680) | [5](proofs.md#b-1) |
| [Lemma B.2](QFT.pdf#page=24) | Schur orthogonality | [`schur_orthogonality`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1710) | [8](proofs.md#b-2) |
| [Lemma B.3](QFT.pdf#page=24) | Schur–Weyl duality | [`schur_weyl`](../FourierSchur/Foundations/RegisterBlocks.lean#L1150) | [1](proofs.md#b-3) |
| [Lemma B.4](QFT.pdf#page=25) | Unitary branching | [`unitary_branching`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L163) | [6](proofs.md#b-4) |
| [Lemma B.5](QFT.pdf#page=25) | Positive horizontal-strip coefficients | [`lemma_B_5`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L1024) | [6](proofs.md#b-5) |
| [Lemma B.6](QFT.pdf#page=25) | Weyl character formula | [`weyl_character`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1170) | [4](proofs.md#b-6) |
| [Lemma B.7](QFT.pdf#page=25) | Exterior-power Pieri rule | [`lemma_B_7`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L1905) | [3](proofs.md#b-7) |
| [Lemma B.8](QFT.pdf#page=25) | Quadratic Casimir | [`integral_derivative`](../FourierSchur/Foundations/RegisterBlocks.lean#L1656) | [2](proofs.md#b-8) |
| [Lemma B.9](QFT.pdf#page=25) | Schur’s lemma | [`inter_zero`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1384) | [2](proofs.md#b-9) |

## Appendix C

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma C.1](QFT.pdf#page=26) | Binary partition | [`lemma_C_1`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L173) | [6](proofs.md#c-1) |
| [Lemma C.2](QFT.pdf#page=26) | Conditional probabilities | [`lemma_C_2`](../FourierSchur/Hecke/PhaseCorrection.lean#L2591) | [4](proofs.md#c-2) |
| [Lemma C.3](QFT.pdf#page=26) | Interpolation formula for the conditional law | [`lemma_C_3`](../FourierSchur/Foundations/Interpolation.lean#L791) | [3](proofs.md#c-3) |
| [Lemma C.4](QFT.pdf#page=27) | Block tridiagonal system for interpolation | [`lemma_C_4`](../FourierSchur/Hecke/PhaseCorrection.lean#L2549) | [7](proofs.md#c-4) |
| [Algorithm C.1](QFT.pdf#page=27) | Conditional probabilities by block elimination | [`algorithm_C_1`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L227) | [2](proofs.md#algc-1) |

## Appendix D

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma D.1](QFT.pdf#page=29) | Seminormal Hecke form | [`lemma_D_1`](../FourierSchur/MainResults/TransformDefinitions.lean#L2035) | [1](proofs.md#d-1) |
| [Lemma D.2](QFT.pdf#page=29) | Hecke tensor action | [`lemma_D_2`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1394) | [1](proofs.md#d-2) |
| [Lemma D.3](QFT.pdf#page=30) | Factorization by an alphabet split | [`lemma_D_3`](../FourierSchur/SchurTransform/TrimmingCost.lean#L2792) | [5](proofs.md#d-3) |
| [Lemma D.4](QFT.pdf#page=30) | Residual prefixes | [`lemma_D_4`](../FourierSchur/QueryCircuits/QueryKeyCost.lean#L998) | [6](proofs.md#d-4) |
| [Lemma D.5](QFT.pdf#page=30) | Last-row deletion | [`lemma_D_5`](../FourierSchur/RowOperations/LastRow.lean#L148) | [3](proofs.md#d-5) |

## Appendix E

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma E.1](QFT.pdf#page=33) | Finite grid | [`lemma_E_1_approximation`](../FourierSchur/HarmonicAnalysis/HermiteState.lean#L1619) | [8](proofs.md#e-1) |
| [Lemma E.2](QFT.pdf#page=34) | Finite occupation encoder | [`image_integral`](../FourierSchur/AlphabetCircuits/DensePair.lean#L2307) | [2](proofs.md#e-2) |
| [Lemma E.3](QFT.pdf#page=35) | Finite modular shears | [`lemma_E_3`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L2606) | [9](proofs.md#e-3) |

## Appendix F

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma F.1](QFT.pdf#page=36) | Regularization and truncation | [`lemma_F_1_Phi`](../FourierSchur/Interactions/TwistSites.lean#L1657) | [8](proofs.md#f-1) |
| [Lemma F.2](QFT.pdf#page=36) | Binary twist | [`binary`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L1658) | [5](proofs.md#f-2) |
| [Lemma F.3](QFT.pdf#page=36) | Two eigenvalue groups | [`lemma_F_3`](../FourierSchur/Interactions/TwistSites.lean#L1073) | [2](proofs.md#f-3) |
| [Lemma F.4](QFT.pdf#page=36) | Holomorphic dependence | [`lemma_F_4`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L1579) | [4](proofs.md#f-4) |
| [Lemma F.5](QFT.pdf#page=36) | Collective matrix norms | [`lemma_F_5`](../FourierSchur/HarmonicAnalysis/PieriSpectrum.lean#L839) | [1](proofs.md#f-5) |
| [Lemma F.6](QFT.pdf#page=37) | Transport commutators | [`rotations`](../FourierSchur/Interactions/AlphabetTransport.lean#L1543) | [7](proofs.md#f-6) |

## Appendix G

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Theorem G.1](QFT.pdf#page=40) | Short evolutions | [`theorem_G_1_linear`](../FourierSchur/Interactions/AlphabetTransport.lean#L1144) | [2](proofs.md#g-1) |
| [Algorithm G.1](QFT.pdf#page=41) | Extrapolation of product formulas | [`theorem_G_1_linear`](../FourierSchur/Interactions/AlphabetTransport.lean#L1144) | [2](proofs.md#algg-1) |
| [Lemma G.2](QFT.pdf#page=41) | Polygon cancellation | [`polygon_cancellation`](../FourierSchur/Foundations/PulseOperations.lean#L380) | [1](proofs.md#g-2) |
| [Lemma G.3](QFT.pdf#page=42) | Expansion of the grid product | [`linear_words`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L619) | [3](proofs.md#g-3) |
| [Lemma G.4](QFT.pdf#page=42) | Passage from formal series to operators | [`lemma_G_4_linear`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L2281) | [4](proofs.md#g-4) |

## Appendix H

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Lemma H.1](QFT.pdf#page=45) | Initial auxiliary moments | [`h_one_trace`](../FourierSchur/HarmonicAnalysis/HaarGramBound.lean#L2156) | [1](proofs.md#h-1) |

## Appendix I

| Paper | Topic | Lean entry | All links |
|---|---|---|---:|
| [Proposition I.1](QFT.pdf#page=47) | Reduction to collective swap evolutions | [`proposition_I_1`](../FourierSchur/CollectiveSwaps/Reduction.lean#L292) | [2](proofs.md#i-1) |
| [Corollary I.2](QFT.pdf#page=48) | Gate bounds from collective swap simulation | [`corollary_I_2`](../FourierSchur/CollectiveSwaps/GateBounds.lean#L18) | [2](proofs.md#i-2) |

[Supporting results](support.md) · [Verification](verification.md)
