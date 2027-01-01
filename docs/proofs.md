# Proofs by paper item

[English index](correspondence.md) · [中文索引](correspondence.zh.md) · [Supporting results](support.md)

Names below omit the common `FourierSchur.` prefix. Links point into the checked build inputs.

<a id="1-1"></a>

### [Theorem 1.1](QFT.pdf#page=1) · Gate bounds

- [`Paper.theorem_1_1`](../QFT.lean#L17)
- [`Main.theorem_1_1`](../FourierSchur/MainResults/Theorem.lean#L887)
- [`Main.paper_instances`](../FourierSchur/MainResults/Theorem.lean#L910)
- [`Main.paper_numerical_bounds`](../FourierSchur/MainResults/Theorem.lean#L914)
- [`Main.paper_fixed_dimension`](../FourierSchur/MainResults/Theorem.lean#L925)
- [`MainNumerical.generated_width`](../FourierSchur/MainResults/Theorem.lean#L936)
- [`MainNumerical.paper_generated`](../FourierSchur/MainResults/Theorem.lean#L939)
- [`MainNumerical.paper_numerical_bounds`](../FourierSchur/MainResults/Theorem.lean#L942)
- [`MainNumerical.paper_occupied_bounds`](../FourierSchur/MainResults/Theorem.lean#L953)
- [`MainInstall.Recursive.start_and_replace`](../FourierSchur/MainResults/Theorem.lean#L72)
- [`RecursiveCompiler.TensorLive.base_allow`](../FourierSchur/MainResults/Theorem.lean#L474)
- [`RecursiveCompiler.TensorLive.root`](../FourierSchur/MainResults/RecursiveConstruction.lean#L1073)
- [`RecursiveCompiler.TensorLive.price_bank`](../FourierSchur/MainResults/Theorem.lean#L566)
- [`RecursiveCompiler.TensorLive.replace`](../FourierSchur/MainResults/Theorem.lean#L790)
- [`RecursiveCompiler.TensorLive.reuse`](../FourierSchur/MainResults/Theorem.lean#L721)
- [`RecursiveCompiler.TensorLive.dyadic_gap`](../FourierSchur/MainResults/Theorem.lean#L837)
- [`RecursiveCompiler.TensorLive.ascend`](../FourierSchur/MainResults/Theorem.lean#L846)

<a id="2-1"></a>

### [Definition 2.1](QFT.pdf#page=2) · Circuit model

- [`Model.implements_iff_opNorm`](../FourierSchur/Foundations/CircuitModel.lean#L197)
- [`Model.clean_block`](../FourierSchur/Foundations/CircuitModel.lean#L160)
- [`Model.Within.reverse`](../FourierSchur/Foundations/CircuitModel.lean#L221)
- [`Model.Generation.descriptions_exist`](../FourierSchur/Foundations/CircuitModel.lean#L533)
- [`Model.Generation.Accurate.symm`](../FourierSchur/Foundations/CircuitModel.lean#L506)
- [`FourierCode.length_bits`](../FourierSchur/Uniformity/GeneratedCircuits.lean#L2234)
- [`SchurCode.wire_count`](../FourierSchur/RepresentationTheory/SchurEncoding.lean#L195)
- [`FourierCode.wires`](../FourierSchur/Uniformity/GeneratedCircuits.lean#L2228)
- [`SchurCode.output_injective`](../FourierSchur/RepresentationTheory/SchurEncoding.lean#L141)
- [`Physical.mem_iff`](../FourierSchur/MainResults/TransformDefinitions.lean#L1213)
- [`Bridge.schur_iff`](../FourierSchur/HarmonicAnalysis/FockExpansion.lean#L193)
- [`Bridge.clean_iff`](../FourierSchur/HarmonicAnalysis/FockExpansion.lean#L182)
- [`MachineCount.countable_graphs`](../FourierSchur/Synthesis/DenseLibrary.lean#L734)
- [`RecordUnique.run_eq`](../FourierSchur/Synthesis/DenseLibrary.lean#L2303)
- [`Coded.countable`](../FourierSchur/Synthesis/DenseLibrary.lean#L3541)
- [`Coded.uniform_mem`](../FourierSchur/Synthesis/DenseLibrary.lean#L3550)
- [`FlipTM.uniform`](../FourierSchur/Synthesis/DenseLibrary.lean#L3480)
- [`TMAdjoint.uniform_dagger`](../FourierSchur/Encodings/RectCreateRoute.lean#L2350)
- [`TMAdjoint.uniform_dagger_iff`](../FourierSchur/Encodings/RectCreateRoute.lean#L2369)
- [`TMAdjoint.uniform_append`](../FourierSchur/Encodings/RectCreateRoute.lean#L2375)
- [`TMFull.tape`](../FourierSchur/SchurTransform/Padding.lean#L158)

<a id="3-1"></a>

### [Lemma 3.1](QFT.pdf#page=4) · Schur-to-Fourier reduction

- [`SchurDirect.fixed_length`](../FourierSchur/RowOperations/RowCutBound.lean#L1627)
- [`SchurCoherent.lemma_3_1`](../FourierSchur/RowOperations/RowRecursionSplitLength.lean#L1154)
- [`SmallUniform.lemma_3_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1089)

<a id="3-2"></a>

### [Proposition 3.2](QFT.pdf#page=4) · Fourier reduction

- [`RecursiveCompiler.Substitution.proposition_3_2`](../FourierSchur/Recursion/MarketExactSwap.lean#L180)
- [`RecursiveCompiler.Substitution.proposition_3_2_swap`](../FourierSchur/Recursion/MarketExactSwap.lean#L101)
- [`RecursiveCompiler.Substitution.proposition_3_2_tensor`](../FourierSchur/Recursion/MarketDescent.lean#L378)

<a id="3-3"></a>

### [Lemma 3.3](QFT.pdf#page=4) · Tensor-power reduction

- [`TensorFinal.lemma_3_3`](../FourierSchur/Interactions/PriceChecked.lean#L513)
- [`MainTensor.lemma_3_3`](../FourierSchur/MatrixMultiplication/Supplied.lean#L616)
- [`MainTensor.lemma_3_3_replace`](../FourierSchur/MatrixMultiplication/Supplied.lean#L642)
- [`MainTensor.lemma_3_3_generated`](../FourierSchur/MatrixMultiplication/Supplied.lean#L659)
- [`RecursiveCompiler.TensorLive.replace`](../FourierSchur/MainResults/Theorem.lean#L790)
- [`RecursiveCompiler.TensorLive.ascend`](../FourierSchur/MainResults/Theorem.lean#L846)

<a id="4-1"></a>

### [Lemma 4.1](QFT.pdf#page=6) · Coset embedding

- [`CosetFirst.coset`](../FourierSchur/QueryCircuits/QueryScanSort.lean#L868)
- [`Canonical.phase_convention`](../FourierSchur/Foundations/GateBounds.lean#L2141)
- [`SchurAssembly.support`](../FourierSchur/Foundations/GateBounds.lean#L1835)
- [`Coset.fullJ_inner`](../FourierSchur/Foundations/CircuitModel.lean#L1962)
- [`CosetJoint.basis_image`](../FourierSchur/MainResults/TransformDefinitions.lean#L1016)
- [`CosetJoint.equation_2_6`](../FourierSchur/MainResults/TransformDefinitions.lean#L1047)
- [`SmallUniform.lemma_4_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1211)

<a id="4-2"></a>

### [Theorem 4.2](QFT.pdf#page=6) · Refinement preparation and decoding

- [`Refine.theorem_4_2`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3115)
- [`Refine.prepare`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3090)
- [`Refine.decode`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3097)
- [`Refine.at_precision`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3109)
- [`SmallUniform.theorem_4_2_generated`](../FourierSchur/Uniformity/PositiveVariableMiddlePrepare.lean#L381)

<a id="alg4-1"></a>

### [Algorithm 4.1](QFT.pdf#page=6) · Full Schur transform

- [`SmallUniform.algorithm_4_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1096)
- [`Coset.algorithm41`](../FourierSchur/Foundations/CircuitModel.lean#L2127)
- [`SchurBasis.algorithm41`](../FourierSchur/Foundations/GateBounds.lean#L897)
- [`Bridge.algorithm_4_1`](../FourierSchur/HarmonicAnalysis/FockExpansion.lean#L203)

<a id="alg4-2"></a>

### [Algorithm 4.2](QFT.pdf#page=7) · Positive refinement preparation

- [`RefineMatch.coherent`](../FourierSchur/CircuitPrimitives/CapacityInput.lean#L1885)
- [`RefineEnd.forward`](../FourierSchur/Uniformity/LetterEncoding.lean#L1859)
- [`Refine.theorem_4_2`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3115)
- [`SmallUniform.algorithm_4_2_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L340)
- [`SmallUniform.algorithm_4_2_binary`](../FourierSchur/SchurTransform/FullTransform.lean#L363)

<a id="4-3"></a>

### [Lemma 4.3](QFT.pdf#page=8) · Uniform orders

- [`Fisher.uniform_orders`](../FourierSchur/SchurTransform/LabelConversion.lean#L2226)
- [`Fisher.target_lists`](../FourierSchur/SchurTransform/LabelConversion.lean#L2139)
- [`Fisher.single_order`](../FourierSchur/SchurTransform/LabelConversion.lean#L2253)
- [`Fisher.bounded_cost`](../FourierSchur/SchurTransform/LabelConversion.lean#L2212)

<a id="4-4"></a>

### [Lemma 4.4](QFT.pdf#page=8) · Uniform multiset shuffles

- [`MultisetShuffle.shuffle`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L2035)
- [`MultisetShuffle.tiny`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L1983)
- [`MultisetShuffle.via_sort`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L2061)
- [`ShuffleEncoding.physical`](../FourierSchur/QueryCircuits/QueryKeyCost.lean#L2580)
- [`ShuffleEncoding.plain`](../FourierSchur/QueryCircuits/QueryKeyCost.lean#L2564)

<a id="4-5"></a>

### [Lemma 4.5](QFT.pdf#page=9) · Conversion of Schur labels

- [`LabelConversion.physical`](../FourierSchur/SchurTransform/LabelConversion.lean#L1867)
- [`LabelConversion.full_physical`](../FourierSchur/SchurTransform/LabelConversion.lean#L1876)
- [`LabelConversion.schur_circuit`](../FourierSchur/SchurTransform/LabelConversion.lean#L1897)
- [`LabelConversion.polylog`](../FourierSchur/SchurTransform/LabelConversion.lean#L1880)
- [`MainNumerical.convert_exact`](../FourierSchur/Workspace/Rate.lean#L675)
- [`MainNumerical.convert_cost`](../FourierSchur/Workspace/Rate.lean#L687)
- [`MainNumerical.convertAt_print`](../FourierSchur/Workspace/Rate.lean#L719)

<a id="5-1"></a>

### [Definition 5.1](QFT.pdf#page=9) · Paired-word encodings

- [`Hecke.weighted_gram`](../FourierSchur/Hecke/Algebra.lean#L400)
- [`Hecke.weighted_at_one`](../FourierSchur/Hecke/Algebra.lean#L429)
- [`Encoding.paired_gram`](../FourierSchur/Foundations/Encodings.lean#L481)
- [`HeckeBase.W_at_one`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L1860)
- [`HeckePermutation.V_Fourier`](../FourierSchur/SchurTransform/TrimmingCircuit.lean#L3528)
- [`HeckePermutation.V_isometry`](../FourierSchur/SchurTransform/TrimmingCircuit.lean#L3538)
- [`HeckePermutation.coherent_iso`](../FourierSchur/SchurTransform/TrimmingCircuit.lean#L3568)
- [`HeckePermutation.forward`](../FourierSchur/SchurTransform/TrimmingCircuit.lean#L3555)
- [`HeckePermutation.backward`](../FourierSchur/SchurTransform/TrimmingCircuit.lean#L3559)

<a id="5-2"></a>

### [Lemma 5.2](QFT.pdf#page=10) · Encoding a rectangle

- [`RectEncoder.encode`](../FourierSchur/RowOperations/RowCutBound.lean#L371)
- [`RectEncoder.exponential`](../FourierSchur/RowOperations/RowCutBound.lean#L418)
- [`RectEncoder.normalized`](../FourierSchur/RowOperations/RowCutBound.lean#L457)

<a id="5-3"></a>

### [Lemma 5.3](QFT.pdf#page=10) · Permutation encoding

- [`RecursiveCompiler.Permutation.lemma_5_3`](../FourierSchur/Recursion/WheelFold.lean#L450)

<a id="5-4"></a>

### [Lemma 5.4](QFT.pdf#page=10) · Tableau transposition

- [`Transpose.lemma_5_4`](../FourierSchur/RepresentationTheory/TableauTransposition.lean#L191)
- [`Transpose.signed_fourier`](../FourierSchur/RepresentationTheory/TableauTransposition.lean#L206)

<a id="5-5"></a>

### [Lemma 5.5](QFT.pdf#page=10) · Appending lower rows

- [`RecursiveCompiler.Strict.UniformStop.lemma_5_5`](../FourierSchur/RowOperations/AppendLowerRows.lean#L484)

<a id="alg5-1"></a>

### [Algorithm 5.1](QFT.pdf#page=11) · Compilation of the inverse QFT

- [`RecursiveCompiler.Roll.algorithm_5_1`](../FourierSchur/Fourier/InverseCompilation.lean#L181)

<a id="alg5-2"></a>

### [Algorithm 5.2](QFT.pdf#page=12) · Appending lower rows

- [`RecursiveCompiler.Strict.UniformStop.algorithm_5_2`](../FourierSchur/RowOperations/AppendLowerRows.lean#L492)

<a id="5-6"></a>

### [Lemma 5.6](QFT.pdf#page=13) · Row-cut estimate

- [`CutLaw.lemma_5_6`](../FourierSchur/RowOperations/RowCutBound.lean#L2860)
- [`CutLaw.lemma_5_6_quartic`](../FourierSchur/RowOperations/RowCutBound.lean#L2879)
- [`CutLaw.inserted_iso`](../FourierSchur/RowOperations/RowRecursionSplitLength.lean#L1908)

<a id="alg5-3"></a>

### [Algorithm 5.3](QFT.pdf#page=14) · Permutation encoding

- [`RecursiveCompiler.StopLoop.Trigger.algorithm_5_3`](../FourierSchur/Recursion/RelayTick.lean#L563)

<a id="6-1"></a>

### [Lemma 6.1](QFT.pdf#page=14) · Hecke basis change

- [`MainPhysical.Digital.lemma_6_1`](../FourierSchur/Hecke/BasisChange.lean#L3382)
- [`MainPhysical.Digital.lemma_6_1_recorded`](../FourierSchur/Hecke/BasisChange.lean#L3404)
- [`MainPhysical.Digital.shared_device`](../FourierSchur/Hecke/BasisChange.lean#L3434)
- [`MainLayer.provision`](../FourierSchur/Hecke/BasisChange.lean#L3321)

<a id="6-2"></a>

### [Definition 6.2](QFT.pdf#page=15) · Regularized connection operators

- [`Transport.compensated_endpoint`](../FourierSchur/Interactions/CollectiveOperators.lean#L2077)
- [`Transport.finite_endpoint`](../FourierSchur/Interactions/CollectiveOperators.lean#L1904)
- [`HilbertConnection.lemma_F_1_Phi`](../FourierSchur/Interactions/TwistSites.lean#L933)
- [`HilbertConnection.lemma_F_1_C`](../FourierSchur/Interactions/TwistSites.lean#L963)

<a id="6-3"></a>

### [Lemma 6.3](QFT.pdf#page=15) · Basis transformation up to phases

- [`TwoGroupsConclusion.lemma_6_3`](../FourierSchur/Hecke/PhaseCorrection.lean#L212)
- [`TwoGroupsLevels.lemma_6_3`](../FourierSchur/SchurTransform/Padding.lean#L1086)

<a id="6-4"></a>

### [Lemma 6.4](QFT.pdf#page=16) · Phase correction

- [`TwoGroupsConclusion.lemma_6_4`](../FourierSchur/Hecke/PhaseCorrection.lean#L246)
- [`TwoGroupsCoherent.coherent`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L1491)
- [`HolomorphicPhase.lemma_6_4`](../FourierSchur/Hecke/InitialState.lean#L1747)
- [`PhaseLogComplete.lemma_6_4`](../FourierSchur/SchurTransform/TrimmingCost.lean#L1879)
- [`Transport.lemma_6_4_remainder`](../FourierSchur/Interactions/CollectiveOperators.lean#L1803)

<a id="7-1"></a>

### [Proposition 7.1](QFT.pdf#page=16) · Collective interactions from tensor powers

- [`PulseSlot.Variable.Physical.Digit.Unified.tensor_powers`](../FourierSchur/PulseGeneration/BookFineColumn.lean#L1366)
- [`PulseSlot.Variable.Physical.Digit.Unified.proposition_7_1`](../FourierSchur/Interactions/CollectiveSimulation.lean#L1073)
- [`PulseSlot.Variable.Physical.Digit.Unified.tensor_calls`](../FourierSchur/Hecke/BasisChange.lean#L2018)
- [`PulseSlot.Variable.Physical.Digit.Unified.collective_interactions`](../FourierSchur/PulseGeneration/BookFineColumn.lean#L881)
- [`PulseSlot.Variable.Physical.Digit.Unified.tensor_records`](../FourierSchur/PulseGeneration/BookFineColumn.lean#L463)

<a id="7-2"></a>

### [Lemma 7.2](QFT.pdf#page=18) · Degree-four commutator identity

- [`FockInteraction.lemma_7_2`](../FourierSchur/Interactions/CommutatorIdentity.lean#L643)
- [`FockPhysical.physical_expansion`](../FourierSchur/CircuitPrimitives/TwistFlatChart.lean#L1685)
- [`FockCoordinate.vacuum_wave`](../FourierSchur/HarmonicAnalysis/PulseGridBoxes.lean#L697)
- [`FockCoordinate.position_action`](../FourierSchur/HarmonicAnalysis/PulseGridBoxes.lean#L754)
- [`FockCoordinate.momentum_action`](../FourierSchur/HarmonicAnalysis/PulseGridBoxes.lean#L777)
- [`FockSchrodinger.lemma_7_2_coordinates`](../FourierSchur/Arithmetic/FisherSampling.lean#L1772)
- [`FockSchrodinger.isometric`](../FourierSchur/Arithmetic/FisherSampling.lean#L1729)
- [`FockSchrodinger.coordinate_star`](../FourierSchur/Arithmetic/FisherSampling.lean#L1721)

<a id="7-3"></a>

### [Lemma 7.3](QFT.pdf#page=18) · Approximate unitary designs

- [`DesignFinal.lemma_7_3`](../FourierSchur/Interactions/ApproximateDesigns.lean#L3160)
- [`DesignWalk.lemma_7_3_comparison`](../FourierSchur/Interactions/CommutatorIdentity.lean#L2355)
- [`DesignWalk.lemma_7_3_positive`](../FourierSchur/Interactions/CommutatorIdentity.lean#L2362)

<a id="7-4"></a>

### [Lemma 7.4](QFT.pdf#page=19) · Moments along short pulse sequences

- [`HaarDynamics.lemma_7_4`](../FourierSchur/HarmonicAnalysis/HaarFinalTraceGroup.lean#L1038)
- [`HaarDynamics.lemma_7_4_reference`](../FourierSchur/HarmonicAnalysis/HaarFinalTraceGroup.lean#L1066)
- [`HaarDynamics.lemma_7_4_arbitrary`](../FourierSchur/HarmonicAnalysis/HaarFinalTraceGroup.lean#L1104)
- [`HaarDynamics.lemma_7_4_schedule`](../FourierSchur/HarmonicAnalysis/HaarFinalTraceGroup.lean#L1209)

<a id="alg7-1"></a>

### [Algorithm 7.1](QFT.pdf#page=19) · Simulation on the padded alphabet

- [`PulseSlot.Variable.Physical.Query.Wire.dense_real_reference`](../FourierSchur/PulseCircuits/SparseCapSeedTimeRequest.lean#L1159)
- [`PulseSlot.Variable.Physical.Query.Wire.timedProgram_issue`](../FourierSchur/PulseGeneration/BookFineRate.lean#L326)
- [`PulseSlot.Variable.Physical.Query.Wire.algorithm7_1`](../FourierSchur/PulseGeneration/BookFineRate.lean#L663)

<a id="alg7-2"></a>

### [Algorithm 7.2](QFT.pdf#page=20) · Pulse on separate groups

- [`DigitalPulse.Edge.Dispatch.Coordinate.Level.algorithm7_2_at`](../FourierSchur/PulseGeneration/BookFineUniversal.lean#L1235)
- [`DigitalPulse.Edge.Dispatch.Coordinate.Level.billed`](../FourierSchur/PulseGeneration/BookFineUniversal.lean#L293)
- [`DigitalPulse.Edge.Dispatch.Coordinate.Level.sparse_billed`](../FourierSchur/PulseGeneration/BookFineUniversal.lean#L309)
- [`DigitalPulse.Edge.algorithm_7_2`](../FourierSchur/SparsePulses/SampleFull.lean#L2643)
- [`DigitalPulse.Edge.Directory.Connect.Clock.Wave.Basis.Wide.algorithm7_2`](../FourierSchur/PulseGeneration/BookFineLevel.lean#L242)
- [`DigitalPulse.Edge.Dispatch.Coordinate.Level.algorithm7_2`](../FourierSchur/PulseGeneration/BookFineUniversal.lean#L116)
- [`DigitalPulse.Edge.Scanned.algorithm_7_2`](../FourierSchur/PulseCircuits/TapePrinted.lean#L667)
- [`DigitalPulse.Edge.WithControl.algorithm_7_2`](../FourierSchur/PulseCircuits/VisitAlgorithm.lean#L42)

<a id="8-1"></a>

### [Lemma 8.1](QFT.pdf#page=21) · Polynomial action

- [`Shears.occupation_isometry`](../FourierSchur/Discretization/GridCutoffKernel.lean#L422)
- [`Shears.occupation_action`](../FourierSchur/Discretization/GridCutoffKernel.lean#L710)
- [`Shears.ideal_rows`](../FourierSchur/Discretization/GridCutoffKernel.lean#L738)
- [`Shears.three_shears`](../FourierSchur/Discretization/GridCutoffKernel.lean#L475)
- [`Shears.wave_action`](../FourierSchur/Discretization/GridCutoffKernel.lean#L511)
- [`Shears.vacuum_unitary`](../FourierSchur/Discretization/GridCutoffKernel.lean#L503)

<a id="8-2"></a>

### [Lemma 8.2](QFT.pdf#page=21) · Reversible matrix products

- [`IntegerGates.fresh_result`](../FourierSchur/Synthesis/EffectiveLibrary.lean#L1035)
- [`IntegerGates.reversible_matrix_products`](../FourierSchur/Synthesis/EffectiveLibrary.lean#L1017)

<a id="alg8-1"></a>

### [Algorithm 8.1](QFT.pdf#page=21) · Matrix-controlled tensor-power unitary

- [`TensorCall.shear`](../FourierSchur/TensorPowers/ControlledTransform.lean#L2200)
- [`TensorCall.hamiltonian`](../FourierSchur/RowOperations/RowRecursionSplitLength.lean#L292)
- [`TensorFinal.lemma_3_3`](../FourierSchur/Interactions/PriceChecked.lean#L513)
- [`MainTensor.algorithm_8_1`](../FourierSchur/MatrixMultiplication/Supplied.lean#L405)
- [`MainTensor.algorithm_8_1_generated`](../FourierSchur/MatrixMultiplication/Supplied.lean#L417)
- [`MainTensor.algorithm_8_1_gates`](../FourierSchur/MatrixMultiplication/Supplied.lean#L429)
- [`MainTensor.lemma_3_3_replace`](../FourierSchur/MatrixMultiplication/Supplied.lean#L642)
- [`RecursiveCompiler.TensorLive.replace`](../FourierSchur/MainResults/Theorem.lean#L790)

<a id="8-3"></a>

### [Lemma 8.3](QFT.pdf#page=22) · Exact rational identity

- [`NineQuarters.effective_witness`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L400)
- [`NineQuarters.search_correct`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L390)
- [`NineQuarters.omega_bound`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L333)
- [`NineQuarters.nine_quarters`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L328)

<a id="a-1"></a>

### [Lemma A.1](QFT.pdf#page=22) · Reversible evaluation

- [`FanInTwo.reversible`](../FourierSchur/Uniformity/ReversibleEvaluation.lean#L546)
- [`FanInTwo.bijective`](../FourierSchur/Uniformity/ReversibleEvaluation.lean#L556)

<a id="a-2"></a>

### [Lemma A.2](QFT.pdf#page=22) · Elementary functions

- [`A2TM.lemma_A_2`](../FourierSchur/RowOperations/RowCutBound.lean#L104)
- [`A2TM.Computes.clock`](../FourierSchur/RowOperations/RowCutBound.lean#L51)
- [`A2TM.uniform_tables`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L779)
- [`Elementary.arithmetic`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2700)
- [`Elementary.divide`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2725)
- [`Elementary.logarithm`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2686)
- [`Elementary.square_root`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2710)
- [`Elementary.arctangent`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2677)
- [`Elementary.exponential`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2657)
- [`Elementary.sine`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2665)
- [`Elementary.cosine`](../FourierSchur/CircuitPrimitives/CountPhase.lean#L2671)

<a id="a-3"></a>

### [Lemma A.3](QFT.pdf#page=22) · Controlled elementary gates

- [`Control.controlled_exact`](../FourierSchur/Synthesis/DenseLibrary.lean#L1736)
- [`Control.angle_register`](../FourierSchur/Synthesis/DenseLibrary.lean#L1669)
- [`Control.fixed_angle_circuit`](../FourierSchur/Synthesis/DenseLibrary.lean#L1720)

<a id="a-4"></a>

### [Lemma A.4](QFT.pdf#page=22) · Sorting networks

- [`Primitives.sorting_network`](../FourierSchur/RepresentationTheory/CharacterIsomorphism.lean#L611)
- [`Primitives.sorter_ordered`](../FourierSchur/RepresentationTheory/CharacterIsomorphism.lean#L582)

<a id="a-5"></a>

### [Lemma A.5](QFT.pdf#page=22) · Reversible routing

- [`StableRouting.physical`](../FourierSchur/ExteriorPowers/MomentEstimates.lean#L3088)
- [`StableRouting.stable`](../FourierSchur/ExteriorPowers/MomentEstimates.lean#L3019)
- [`Compaction.stable_prefix`](../FourierSchur/SchurTransform/TrimmingCost.lean#L268)
- [`Compaction.physical`](../FourierSchur/SchurTransform/TrimmingCost.lean#L311)
- [`SortedJoin.predecessor_spec`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L933)
- [`SortedJoin.exact_spec`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L976)
- [`SortedJoin.physical`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L1085)
- [`ExactPrefix.segments_physical`](../FourierSchur/CircuitPrimitives/ShearGatesDigits.lean#L2786)
- [`ExactPrefix.ordinary_physical`](../FourierSchur/CircuitPrimitives/ShearGatesDigits.lean#L2792)
- [`CapacityRouting.assigned`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L3407)
- [`CapacityRouting.vacant`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L3431)
- [`CapacityCost.physical`](../FourierSchur/Fourier/RestrictedTransform.lean#L3207)
- [`CapacityInput.physical`](../FourierSchur/CircuitPrimitives/CapacityInput.lean#L138)
- [`CapacityPayload.unchanged_trace`](../FourierSchur/Hecke/InitialState.lean#L3202)
- [`CapacityPayload.physical`](../FourierSchur/Hecke/InitialState.lean#L3231)

<a id="a-6"></a>

### [Lemma A.6](QFT.pdf#page=23) · Finite gate synthesis

- [`TMUniform.lemma_A_6`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3389)
- [`TMUniform.uniform`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3376)
- [`TMReal.uniform_synthesis`](../FourierSchur/RowOperations/RowCutBound.lean#L1780)

<a id="a-7"></a>

### [Lemma A.7](QFT.pdf#page=23) · Symmetric-group QFT

- [`SmallUniform.lemma_A_7`](../FourierSchur/ExteriorPowers/WireOperations.lean#L1699)
- [`SmallUniform.generatedQFT_dyadic`](../FourierSchur/ExteriorPowers/WireOperations.lean#L1683)
- [`SmallUniform.generatedQFT_forward`](../FourierSchur/ExteriorPowers/WireOperations.lean#L1690)
- [`SmallUniform.generatedQFT_inverse`](../FourierSchur/ExteriorPowers/WireOperations.lean#L1692)
- [`SmallUniform.lemma_A_7_reciprocal`](../FourierSchur/RowOperations/RowExtensionPrinterChain.lean#L3303)

<a id="a-8"></a>

### [Lemma A.8](QFT.pdf#page=23) · Binary QFT

- [`BinaryQFT.binary_qft`](../FourierSchur/Fourier/BinaryTransform.lean#L587)
- [`BinaryQFT.centered_qft`](../FourierSchur/Fourier/BinaryTransform.lean#L787)

<a id="a-9"></a>

### [Lemma A.9](QFT.pdf#page=23) · Amplitude amplification

- [`Errors.amplitude_amplification`](../FourierSchur/Foundations/ErrorBounds.lean#L288)
- [`Errors.program_correct`](../FourierSchur/Foundations/ErrorBounds.lean#L321)
- [`Errors.program_cost`](../FourierSchur/Foundations/ErrorBounds.lean#L334)

<a id="a-10"></a>

### [Lemma A.10](QFT.pdf#page=23) · Continuous Fourier transform

- [`Errors.radianUnitary_eq`](../FourierSchur/Foundations/ErrorBounds.lean#L407)
- [`Errors.radian_integral`](../FourierSchur/Foundations/ErrorBounds.lean#L419)
- [`Errors.radian_of_derivative`](../FourierSchur/Foundations/ErrorBounds.lean#L431)
- [`Errors.derivative_of_radian`](../FourierSchur/Foundations/ErrorBounds.lean#L451)

<a id="a-11"></a>

### [Lemma A.11](QFT.pdf#page=24) · Induced channel error

- [`Diamond.induced_channel_error`](../FourierSchur/QueryCircuits/QueryKeyBase.lean#L1246)

<a id="b-1"></a>

### [Lemma B.1](QFT.pdf#page=24) · Young’s orthogonal form

- [`YoungForm.lemma_B_1`](../FourierSchur/Foundations/GateBounds.lean#L1680)
- [`Tableaux.blocked_axial`](../FourierSchur/Foundations/CircuitModel.lean#L1468)
- [`YoungIrrep.irreducible`](../FourierSchur/Foundations/GateBounds.lean#L1333)
- [`YoungIrrep.inequivalent`](../FourierSchur/Foundations/GateBounds.lean#L1262)
- [`YoungClassification.exhaustive`](../FourierSchur/RepresentationTheory/YoungClassification.lean#L91)

<a id="b-2"></a>

### [Lemma B.2](QFT.pdf#page=24) · Schur orthogonality

- [`Orthogonality.schur_orthogonality`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1710)
- [`Orthogonality.coefficient_basis`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1777)
- [`Orthogonality.qft_columns`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1630)
- [`YoungComplete.coherent_gram`](../FourierSchur/Foundations/GateBounds.lean#L2094)
- [`Coherent.qft_bijective`](../FourierSchur/RepresentationTheory/SchurEncoding.lean#L314)
- [`Coherent.qft_inner`](../FourierSchur/RepresentationTheory/SchurEncoding.lean#L317)
- [`Coherent.qft_inverse`](../FourierSchur/RepresentationTheory/SchurEncoding.lean#L310)
- [`Coherent.inverse_qft`](../FourierSchur/RepresentationTheory/SchurEncoding.lean#L306)

<a id="b-3"></a>

### [Lemma B.3](QFT.pdf#page=24) · Schur–Weyl duality

- [`UnitaryIrrep.schur_weyl`](../FourierSchur/Foundations/RegisterBlocks.lean#L1150)

<a id="b-4"></a>

### [Lemma B.4](QFT.pdf#page=25) · Unitary branching

- [`UnitaryBranching.unitary_branching`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L163)
- [`UnitaryBranching.multiplicity_one`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L150)
- [`UnitaryBranching.coordinates_action`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L245)
- [`UnitaryBranching.gtBasis_coordinates`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L256)
- [`CanonicalGT.canonical_step`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L686)
- [`CanonicalGT.gt_step`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L673)

<a id="b-5"></a>

### [Lemma B.5](QFT.pdf#page=25) · Positive horizontal-strip coefficients

- [`StripInstance.lemma_B_5`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L1024)
- [`StripLaw.lemma_B_5`](../FourierSchur/MainResults/TransformDefinitions.lean#L1901)
- [`StripRows.displayed_formula`](../FourierSchur/Uniformity/GeneratedCircuits.lean#L352)
- [`Refinement.strip_coefficient`](../FourierSchur/Foundations/Interpolation.lean#L2229)
- [`Canonical.phase_convention`](../FourierSchur/Foundations/GateBounds.lean#L2141)
- [`CanonicalGT.amplitude_pos`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L328)

<a id="b-6"></a>

### [Lemma B.6](QFT.pdf#page=25) · Weyl character formula

- [`Character.weyl_character`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1170)
- [`Character.character_quotient`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1145)
- [`Character.character_alternant`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1140)
- [`Character.continuous_schur`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1153)

<a id="b-7"></a>

### [Lemma B.7](QFT.pdf#page=25) · Exterior-power Pieri rule

- [`ExteriorPieri.lemma_B_7`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L1905)
- [`IntegralHighest.highest_weight_space`](../FourierSchur/Arithmetic/FisherSampling.lean#L2007)
- [`ExteriorRepresentation.wedge_dual_equiv`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L177)

<a id="b-8"></a>

### [Lemma B.8](QFT.pdf#page=25) · Quadratic Casimir

- [`CasimirTwist.integral_derivative`](../FourierSchur/Foundations/RegisterBlocks.lean#L1656)
- [`CasimirTwist.lemma_B_8`](../FourierSchur/Foundations/RegisterBlocks.lean#L1663)

<a id="b-9"></a>

### [Lemma B.9](QFT.pdf#page=25) · Schur’s lemma

- [`Orthogonality.inter_zero`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1384)
- [`Orthogonality.inter_scalar`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1389)

<a id="c-1"></a>

### [Lemma C.1](QFT.pdf#page=26) · Binary partition

- [`COne.lemma_C_1`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L173)
- [`COne.lemma_C_1_masked`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L179)
- [`COne.polynomial`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L164)
- [`COne.all_lists`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L2856)
- [`COne.all_masks`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L2862)
- [`SmallUniform.lemma_C_1_generated`](../FourierSchur/SchurTransform/SmallAlphabet.lean#L1165)

<a id="c-2"></a>

### [Lemma C.2](QFT.pdf#page=26) · Conditional probabilities

- [`CTwo.lemma_C_2`](../FourierSchur/Hecke/PhaseCorrection.lean#L2591)
- [`CTwo.polynomial`](../FourierSchur/Hecke/PhaseCorrection.lean#L2588)
- [`CTwoFixed.fixed`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L274)
- [`SmallUniform.uniform_C_2`](../FourierSchur/Uniformity/PositivePrefixPrint.lean#L363)

<a id="c-3"></a>

### [Lemma C.3](QFT.pdf#page=26) · Interpolation formula for the conditional law

- [`Interpolation.lemma_C_3`](../FourierSchur/Foundations/Interpolation.lean#L791)
- [`Interpolation.prefix_law`](../FourierSchur/Foundations/Interpolation.lean#L240)
- [`Interpolation.principal_norm`](../FourierSchur/Foundations/Interpolation.lean#L773)

<a id="c-4"></a>

### [Lemma C.4](QFT.pdf#page=27) · Block tridiagonal system for interpolation

- [`CBuildTheorem.lemma_C_4`](../FourierSchur/Hecke/PhaseCorrection.lean#L2549)
- [`CBuildTheorem.update`](../FourierSchur/Hecke/PhaseCorrection.lean#L2492)
- [`CBuild.packed_cost`](../FourierSchur/RowOperations/RowsRealize.lean#L511)
- [`CBuild.correct`](../FourierSchur/Encodings/RectCreateRoute.lean#L1261)
- [`CBuild.interval`](../FourierSchur/Encodings/RectCreateRoute.lean#L1271)
- [`CBuildCoherent.coherent`](../FourierSchur/Hecke/PhaseCorrection.lean#L2458)
- [`CFourBits.lemma_C_4_numeric`](../FourierSchur/Synthesis/EffectiveLibrary.lean#L1313)

<a id="algc-1"></a>

### [Algorithm C.1](QFT.pdf#page=27) · Conditional probabilities by block elimination

- [`CTwoAlgorithm.algorithm_C_1`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L227)
- [`CTwoExact.inverse`](../FourierSchur/Hecke/InitialState.lean#L2145)

<a id="d-1"></a>

### [Lemma D.1](QFT.pdf#page=29) · Seminormal Hecke form

- [`HeckePresentation.lemma_D_1`](../FourierSchur/MainResults/TransformDefinitions.lean#L2035)

<a id="d-2"></a>

### [Lemma D.2](QFT.pdf#page=29) · Hecke tensor action

- [`HeckeCharacter.lemma_D_2`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1394)

<a id="d-3"></a>

### [Lemma D.3](QFT.pdf#page=30) · Factorization by an alphabet split

- [`HeckeFactor.lemma_D_3`](../FourierSchur/SchurTransform/TrimmingCost.lean#L2792)
- [`HeckeFactor.retain_smaller`](../FourierSchur/SchurTransform/TrimmingCost.lean#L2801)
- [`HeckeFactor.retain_larger`](../FourierSchur/SchurTransform/TrimmingCost.lean#L2806)
- [`HeckeSuccessive.successive_matrix`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L141)
- [`HeckeSuccessive.unmatched_zero`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L125)

<a id="d-4"></a>

### [Lemma D.4](QFT.pdf#page=30) · Residual prefixes

- [`ThresholdPullback.lemma_D_4`](../FourierSchur/QueryCircuits/QueryKeyCost.lean#L998)
- [`ThresholdPullback.one_letter`](../FourierSchur/QueryCircuits/QueryKeyCost.lean#L1006)
- [`ResidualPrefixes.smallest_pullback`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L549)
- [`ResidualPrefixes.largest_pullback`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L573)
- [`ResidualPrefixes.normalized`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L611)
- [`ResidualPrefixes.residual_tail`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L597)

<a id="d-5"></a>

### [Lemma D.5](QFT.pdf#page=30) · Last-row deletion

- [`LastRow.lemma_D_5`](../FourierSchur/RowOperations/LastRow.lean#L148)
- [`LastRow.factors`](../FourierSchur/RowOperations/LastRow.lean#L138)
- [`BottomProducts.pair_count`](../FourierSchur/Uniformity/LetterEncoding.lean#L1364)

<a id="e-1"></a>

### [Lemma E.1](QFT.pdf#page=33) · Finite grid

- [`GridOperators.lemma_E_1_approximation`](../FourierSchur/HarmonicAnalysis/HermiteState.lean#L1619)
- [`GridOperators.E_contraction`](../FourierSchur/HarmonicAnalysis/HermiteState.lean#L1502)
- [`GridOperators.D_unitary`](../FourierSchur/HarmonicAnalysis/HermiteState.lean#L1454)
- [`BinaryGrid.finite_grid_transform`](../FourierSchur/Uniformity/ReversibleEvaluation.lean#L681)
- [`GaussianPreparation.gaussian_signed`](../FourierSchur/CircuitPrimitives/TwistFlatChart.lean#L2199)
- [`LinearOccupationRetained.coherent`](../FourierSchur/Encodings/RectCorner.lean#L1470)
- [`LinearOccupationRetained.cost`](../FourierSchur/Encodings/RectCorner.lean#L1492)
- [`LinearOccupationRetained.scratch`](../FourierSchur/Encodings/RectCorner.lean#L1496)

<a id="e-2"></a>

### [Lemma E.2](QFT.pdf#page=34) · Finite occupation encoder

- [`CountFull.image_integral`](../FourierSchur/AlphabetCircuits/DensePair.lean#L2307)
- [`CountFull.lemma_E_2`](../FourierSchur/AlphabetCircuits/DensePair.lean#L2432)

<a id="e-3"></a>

### [Lemma E.3](QFT.pdf#page=35) · Finite modular shears

- [`ShearGates.lemma_E_3`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L2606)
- [`ShearGates.supplied`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L2599)
- [`ShearEndJoint.lemma_E_3`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L2412)
- [`ShearEndJoint.supplied`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L2402)
- [`FiniteShears.lemma_E_3`](../FourierSchur/Interactions/CommutatorIdentity.lean#L2121)
- [`MainShearEnd.Compact.lemma_E_3`](../FourierSchur/Workspace/Rate.lean#L357)
- [`MainShearEnd.lemma_E_3`](../FourierSchur/Workspace/Step.lean#L526)
- [`ShearEnd.lemma_E_3`](../FourierSchur/Hecke/PhaseCorrection.lean#L2343)
- [`ShearGatesDecode.lemma_E_3`](../FourierSchur/Uniformity/LetterEncoding.lean#L2460)

<a id="f-1"></a>

### [Lemma F.1](QFT.pdf#page=36) · Regularization and truncation

- [`MixedConnection.lemma_F_1_Phi`](../FourierSchur/Interactions/TwistSites.lean#L1657)
- [`MixedConnection.lemma_F_1_C`](../FourierSchur/Interactions/TwistSites.lean#L1669)
- [`MixedConnection.phi_truncation`](../FourierSchur/Interactions/TwistSites.lean#L1682)
- [`MixedConnection.twist_truncation`](../FourierSchur/Interactions/TwistSites.lean#L1698)
- [`Connection.lemma_F_1_phi`](../FourierSchur/Interactions/TwoGroupLaplacian.lean#L2319)
- [`Connection.lemma_F_1_twist`](../FourierSchur/Interactions/TwoGroupLaplacian.lean#L2341)
- [`HilbertConnection.lemma_F_1_Phi`](../FourierSchur/Interactions/TwistSites.lean#L933)
- [`HilbertConnection.lemma_F_1_C`](../FourierSchur/Interactions/TwistSites.lean#L963)

<a id="f-2"></a>

### [Lemma F.2](QFT.pdf#page=36) · Binary twist

- [`TwistBinary.binary`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L1658)
- [`TwistBinary.lemma_F_2`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L1699)
- [`TwistBinary.lemma_F_2_exists`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L1709)
- [`TwistSites.lemma_F_2`](../FourierSchur/Interactions/TwoGroupCoupling.lean#L724)
- [`TwistSites.lemma_F_2_exists`](../FourierSchur/Interactions/TwoGroupCoupling.lean#L747)

<a id="f-3"></a>

### [Lemma F.3](QFT.pdf#page=36) · Two eigenvalue groups

- [`TwoGroupsAsymptotic.lemma_F_3`](../FourierSchur/Interactions/TwistSites.lean#L1073)
- [`TwoGroupsAsymptotic.eq_F_2`](../FourierSchur/Interactions/TwistSites.lean#L1061)

<a id="f-4"></a>

### [Lemma F.4](QFT.pdf#page=36) · Holomorphic dependence

- [`HolomorphicProduct.lemma_F_4`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L1579)
- [`HolomorphicProduct.matrix_F_4`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L1607)
- [`HolomorphicProduct.phi_words`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L1516)
- [`HolomorphicProduct.twist_words`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L1525)

<a id="f-5"></a>

### [Lemma F.5](QFT.pdf#page=36) · Collective matrix norms

- [`CollectiveNorm.lemma_F_5`](../FourierSchur/HarmonicAnalysis/PieriSpectrum.lean#L839)

<a id="f-6"></a>

### [Lemma F.6](QFT.pdf#page=37) · Transport commutators

- [`TransportLevel.rotations`](../FourierSchur/Interactions/AlphabetTransport.lean#L1543)
- [`TransportLevel.bisections`](../FourierSchur/Interactions/AlphabetTransport.lean#L1582)
- [`DyadicCounts.levels_budget`](../FourierSchur/Interactions/TwoGroupLaplacian.lean#L499)
- [`TransportG2.lemma_F_6_rotations`](../FourierSchur/Interactions/AlphabetTransport.lean#L1081)
- [`TransportG2.lemma_F_6_alphabet`](../FourierSchur/Interactions/AlphabetTransport.lean#L1094)
- [`TransportAdjoint.skew`](../FourierSchur/HarmonicAnalysis/PieriSpectrum.lean#L1639)
- [`Reassociate.pair_width`](../FourierSchur/Interactions/PhaseLogarithm.lean#L964)

<a id="g-1"></a>

### [Theorem G.1](QFT.pdf#page=40) · Short evolutions

- [`GridSymbol.theorem_G_1_linear`](../FourierSchur/Interactions/AlphabetTransport.lean#L1144)
- [`GridSymbol.theorem_G_1_quartic`](../FourierSchur/Interactions/AlphabetTransport.lean#L1166)

<a id="algg-1"></a>

### [Algorithm G.1](QFT.pdf#page=41) · Extrapolation of product formulas

- [`GridSymbol.theorem_G_1_linear`](../FourierSchur/Interactions/AlphabetTransport.lean#L1144)
- [`GridSymbol.theorem_G_1_quartic`](../FourierSchur/Interactions/AlphabetTransport.lean#L1166)

<a id="g-2"></a>

### [Lemma G.2](QFT.pdf#page=41) · Polygon cancellation

- [`Pulse.polygon_cancellation`](../FourierSchur/Foundations/PulseOperations.lean#L380)

<a id="g-3"></a>

### [Lemma G.3](QFT.pdf#page=42) · Expansion of the grid product

- [`GridSymbol.linear_words`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L619)
- [`GridSymbol.quartic_words`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L610)
- [`GridSymbol.WordResult.nodes`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L657)

<a id="g-4"></a>

### [Lemma G.4](QFT.pdf#page=42) · Passage from formal series to operators

- [`DuhamelAllL.lemma_G_4_linear`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L2281)
- [`DuhamelAllL.lemma_G_4_quartic`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L2243)
- [`DuhamelRates.lemma_G_4_linear`](../FourierSchur/Interactions/CommutatorIdentity.lean#L1752)
- [`DuhamelRates.lemma_G_4_quartic`](../FourierSchur/Interactions/CommutatorIdentity.lean#L1724)

<a id="h-1"></a>

### [Lemma H.1](QFT.pdf#page=45) · Initial auxiliary moments

- [`HaarLoops.Product.h_one_trace`](../FourierSchur/HarmonicAnalysis/HaarGramBound.lean#L2156)

<a id="i-1"></a>

### [Proposition I.1](QFT.pdf#page=47) · Reduction to collective swap evolutions

- [`ExteriorFlow.Exchange.proposition_I_1`](../FourierSchur/CollectiveSwaps/Reduction.lean#L292)
- [`ExteriorFlow.Exchange.implemented`](../FourierSchur/CollectiveSwaps/Reduction.lean#L438)

<a id="i-2"></a>

### [Corollary I.2](QFT.pdf#page=48) · Gate bounds from collective swap simulation

- [`MainSwap.corollary_I_2`](../FourierSchur/CollectiveSwaps/GateBounds.lean#L18)
- [`MainSwap.linear_endpoint`](../FourierSchur/CollectiveSwaps/GateBounds.lean#L23)
