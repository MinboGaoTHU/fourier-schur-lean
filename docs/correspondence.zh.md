# 论文与 Lean 对照表

[English](correspondence.md) · [中文](correspondence.zh.md) · [PDF](QFT.pdf) · [TSV](../verification/paper.tsv)

按 50 页版本排列。点击编号查看论文，点击声明查看证明。定义行链接到使用该定义的结论。每行最后一列列出相关引理和实现细节。

## 第 1 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [定理 1.1](QFT.pdf#page=1) | 门数界与统一生成 | [`theorem_1_1`](../QFT.lean#L17) | [17](proofs.md#1-1) |

## 第 2 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [定义 2.1](QFT.pdf#page=2) | 线路模型 | [`implements_iff_opNorm`](../FourierSchur/Foundations/CircuitModel.lean#L197) | [21](proofs.md#2-1) |

## 第 3 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 3.1](QFT.pdf#page=4) | 从 Schur 变换到 Fourier 变换 | [`lemma_3_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1089) | [3](proofs.md#3-1) |
| [命题 3.2](QFT.pdf#page=4) | Fourier 递归归约 | [`proposition_3_2`](../FourierSchur/Recursion/MarketExactSwap.lean#L180) | [3](proofs.md#3-2) |
| [引理 3.3](QFT.pdf#page=4) | 张量幂归约 | [`lemma_3_3`](../FourierSchur/Interactions/PriceChecked.lean#L513) | [6](proofs.md#3-3) |

## 第 4 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 4.1](QFT.pdf#page=6) | 陪集嵌入 | [`lemma_4_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1211) | [7](proofs.md#4-1) |
| [定理 4.2](QFT.pdf#page=6) | 细化态的制备与解码 | [`theorem_4_2`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3115) | [5](proofs.md#4-2) |
| [算法 4.1](QFT.pdf#page=6) | Schur 变换 | [`algorithm_4_1_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L1096) | [4](proofs.md#alg4-1) |
| [算法 4.2](QFT.pdf#page=7) | 正系数细化态制备 | [`algorithm_4_2_generated`](../FourierSchur/SchurTransform/FullTransform.lean#L340) | [5](proofs.md#alg4-2) |
| [引理 4.3](QFT.pdf#page=8) | 均匀置换叠加 | [`uniform_orders`](../FourierSchur/SchurTransform/LabelConversion.lean#L2226) | [4](proofs.md#4-3) |
| [引理 4.4](QFT.pdf#page=8) | 多重集置换的均匀叠加 | [`shuffle`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L2035) | [5](proofs.md#4-4) |
| [引理 4.5](QFT.pdf#page=9) | Schur 标签转换 | [`physical`](../FourierSchur/SchurTransform/LabelConversion.lean#L1867) | [7](proofs.md#4-5) |

## 第 5 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [定义 5.1](QFT.pdf#page=9) | 双字寄存器编码 | [`paired_gram`](../FourierSchur/Foundations/Encodings.lean#L481) | [9](proofs.md#5-1) |
| [引理 5.2](QFT.pdf#page=10) | 矩形编码 | [`encode`](../FourierSchur/RowOperations/RowCutBound.lean#L371) | [3](proofs.md#5-2) |
| [引理 5.3](QFT.pdf#page=10) | 置换编码 | [`lemma_5_3`](../FourierSchur/Recursion/WheelFold.lean#L450) | [1](proofs.md#5-3) |
| [引理 5.4](QFT.pdf#page=10) | 杨表转置 | [`lemma_5_4`](../FourierSchur/RepresentationTheory/TableauTransposition.lean#L191) | [2](proofs.md#5-4) |
| [引理 5.5](QFT.pdf#page=10) | 追加下方各行 | [`lemma_5_5`](../FourierSchur/RowOperations/AppendLowerRows.lean#L484) | [1](proofs.md#5-5) |
| [算法 5.1](QFT.pdf#page=11) | 逆 QFT 的编译 | [`algorithm_5_1`](../FourierSchur/Fourier/InverseCompilation.lean#L181) | [1](proofs.md#alg5-1) |
| [算法 5.2](QFT.pdf#page=12) | 追加下方各行 | [`algorithm_5_2`](../FourierSchur/RowOperations/AppendLowerRows.lean#L492) | [1](proofs.md#alg5-2) |
| [引理 5.6](QFT.pdf#page=13) | 行切分估计 | [`lemma_5_6`](../FourierSchur/RowOperations/RowCutBound.lean#L2860) | [3](proofs.md#5-6) |
| [算法 5.3](QFT.pdf#page=14) | 置换编码 | [`algorithm_5_3`](../FourierSchur/Recursion/RelayTick.lean#L563) | [1](proofs.md#alg5-3) |

## 第 6 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 6.1](QFT.pdf#page=14) | Hecke 基变换 | [`lemma_6_1`](../FourierSchur/Hecke/BasisChange.lean#L3382) | [4](proofs.md#6-1) |
| [定义 6.2](QFT.pdf#page=15) | 正则化联络算子 | [`compensated_endpoint`](../FourierSchur/Interactions/CollectiveOperators.lean#L2077) | [4](proofs.md#6-2) |
| [引理 6.3](QFT.pdf#page=15) | 相差相位的基变换 | [`lemma_6_3`](../FourierSchur/Hecke/PhaseCorrection.lean#L212) | [2](proofs.md#6-3) |
| [引理 6.4](QFT.pdf#page=16) | 相位校正 | [`lemma_6_4`](../FourierSchur/Hecke/PhaseCorrection.lean#L246) | [5](proofs.md#6-4) |

## 第 7 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [命题 7.1](QFT.pdf#page=16) | 由张量幂实现集体相互作用 | [`proposition_7_1`](../FourierSchur/Interactions/CollectiveSimulation.lean#L1073) | [5](proofs.md#7-1) |
| [引理 7.2](QFT.pdf#page=18) | 四阶交换子恒等式 | [`lemma_7_2`](../FourierSchur/Interactions/CommutatorIdentity.lean#L643) | [8](proofs.md#7-2) |
| [引理 7.3](QFT.pdf#page=18) | 近似酉设计 | [`lemma_7_3`](../FourierSchur/Interactions/ApproximateDesigns.lean#L3160) | [3](proofs.md#7-3) |
| [引理 7.4](QFT.pdf#page=19) | 短脉冲序列的矩 | [`lemma_7_4`](../FourierSchur/HarmonicAnalysis/HaarFinalTraceGroup.lean#L1038) | [4](proofs.md#7-4) |
| [算法 7.1](QFT.pdf#page=19) | 补齐字母表上的模拟 | [`dense_real_reference`](../FourierSchur/PulseCircuits/SparseCapSeedTimeRequest.lean#L1159) | [3](proofs.md#alg7-1) |
| [算法 7.2](QFT.pdf#page=20) | 分组脉冲的实现 | [`algorithm7_2_at`](../FourierSchur/PulseGeneration/BookFineUniversal.lean#L1235) | [8](proofs.md#alg7-2) |

## 第 8 节

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 8.1](QFT.pdf#page=21) | 多项式作用 | [`occupation_isometry`](../FourierSchur/Discretization/GridCutoffKernel.lean#L422) | [6](proofs.md#8-1) |
| [引理 8.2](QFT.pdf#page=21) | 可逆矩阵乘法 | [`fresh_result`](../FourierSchur/Synthesis/EffectiveLibrary.lean#L1035) | [2](proofs.md#8-2) |
| [算法 8.1](QFT.pdf#page=21) | 矩阵控制的张量幂酉变换 | [`shear`](../FourierSchur/TensorPowers/ControlledTransform.lean#L2200) | [8](proofs.md#alg8-1) |
| [引理 8.3](QFT.pdf#page=22) | 精确有理恒等式 | [`nine_quarters`](../FourierSchur/MatrixMultiplication/RationalRank.lean#L328) | [4](proofs.md#8-3) |

## 附录 A

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 A.1](QFT.pdf#page=22) | 可逆求值 | [`reversible`](../FourierSchur/Uniformity/ReversibleEvaluation.lean#L546) | [2](proofs.md#a-1) |
| [引理 A.2](QFT.pdf#page=22) | 初等函数 | [`lemma_A_2`](../FourierSchur/RowOperations/RowCutBound.lean#L104) | [11](proofs.md#a-2) |
| [引理 A.3](QFT.pdf#page=22) | 受控基本门 | [`controlled_exact`](../FourierSchur/Synthesis/DenseLibrary.lean#L1736) | [3](proofs.md#a-3) |
| [引理 A.4](QFT.pdf#page=22) | 排序网络 | [`sorting_network`](../FourierSchur/RepresentationTheory/CharacterIsomorphism.lean#L611) | [2](proofs.md#a-4) |
| [引理 A.5](QFT.pdf#page=22) | 可逆路由 | [`physical`](../FourierSchur/ExteriorPowers/MomentEstimates.lean#L3088) | [15](proofs.md#a-5) |
| [引理 A.6](QFT.pdf#page=23) | 有限门集上的综合 | [`lemma_A_6`](../FourierSchur/Synthesis/UniformSynthesis.lean#L3389) | [3](proofs.md#a-6) |
| [引理 A.7](QFT.pdf#page=23) | 对称群 QFT | [`lemma_A_7`](../FourierSchur/ExteriorPowers/WireOperations.lean#L1699) | [5](proofs.md#a-7) |
| [引理 A.8](QFT.pdf#page=23) | 二进制循环群的 QFT | [`binary_qft`](../FourierSchur/Fourier/BinaryTransform.lean#L587) | [2](proofs.md#a-8) |
| [引理 A.9](QFT.pdf#page=23) | 振幅放大 | [`amplitude_amplification`](../FourierSchur/Foundations/ErrorBounds.lean#L288) | [3](proofs.md#a-9) |
| [引理 A.10](QFT.pdf#page=23) | 连续 Fourier 变换 | [`radianUnitary_eq`](../FourierSchur/Foundations/ErrorBounds.lean#L407) | [4](proofs.md#a-10) |
| [引理 A.11](QFT.pdf#page=24) | 诱导信道的误差 | [`induced_channel_error`](../FourierSchur/QueryCircuits/QueryKeyBase.lean#L1246) | [1](proofs.md#a-11) |

## 附录 B

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 B.1](QFT.pdf#page=24) | Young 正交形式 | [`lemma_B_1`](../FourierSchur/Foundations/GateBounds.lean#L1680) | [5](proofs.md#b-1) |
| [引理 B.2](QFT.pdf#page=24) | Schur 正交关系 | [`schur_orthogonality`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1710) | [8](proofs.md#b-2) |
| [引理 B.3](QFT.pdf#page=24) | Schur–Weyl 对偶 | [`schur_weyl`](../FourierSchur/Foundations/RegisterBlocks.lean#L1150) | [1](proofs.md#b-3) |
| [引理 B.4](QFT.pdf#page=25) | 酉群分支规则 | [`unitary_branching`](../FourierSchur/RepresentationTheory/UnitaryBranching.lean#L163) | [6](proofs.md#b-4) |
| [引理 B.5](QFT.pdf#page=25) | 水平条的正系数 | [`lemma_B_5`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L1024) | [6](proofs.md#b-5) |
| [引理 B.6](QFT.pdf#page=25) | Weyl 特征标公式 | [`weyl_character`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1170) | [4](proofs.md#b-6) |
| [引理 B.7](QFT.pdf#page=25) | 外幂 Pieri 规则 | [`lemma_B_7`](../FourierSchur/CircuitPrimitives/DyadicFlag.lean#L1905) | [3](proofs.md#b-7) |
| [引理 B.8](QFT.pdf#page=25) | 二次 Casimir 算子 | [`integral_derivative`](../FourierSchur/Foundations/RegisterBlocks.lean#L1656) | [2](proofs.md#b-8) |
| [引理 B.9](QFT.pdf#page=25) | Schur 引理 | [`inter_zero`](../FourierSchur/Foundations/MatrixMultiplication.lean#L1384) | [2](proofs.md#b-9) |

## 附录 C

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 C.1](QFT.pdf#page=26) | 二进制划分 | [`lemma_C_1`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L173) | [6](proofs.md#c-1) |
| [引理 C.2](QFT.pdf#page=26) | 条件概率 | [`lemma_C_2`](../FourierSchur/Hecke/PhaseCorrection.lean#L2591) | [4](proofs.md#c-2) |
| [引理 C.3](QFT.pdf#page=26) | 条件分布的插值公式 | [`lemma_C_3`](../FourierSchur/Foundations/Interpolation.lean#L791) | [3](proofs.md#c-3) |
| [引理 C.4](QFT.pdf#page=27) | 插值的分块三对角方程组 | [`lemma_C_4`](../FourierSchur/Hecke/PhaseCorrection.lean#L2549) | [7](proofs.md#c-4) |
| [算法 C.1](QFT.pdf#page=27) | 分块消元计算条件概率 | [`algorithm_C_1`](../FourierSchur/CircuitPrimitives/CBuildPadding.lean#L227) | [2](proofs.md#algc-1) |

## 附录 D

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 D.1](QFT.pdf#page=29) | Hecke 代数半正规形式 | [`lemma_D_1`](../FourierSchur/MainResults/TransformDefinitions.lean#L2035) | [1](proofs.md#d-1) |
| [引理 D.2](QFT.pdf#page=29) | Hecke 代数在张量幂上的作用 | [`lemma_D_2`](../FourierSchur/RepresentationTheory/ExteriorRepresentation.lean#L1394) | [1](proofs.md#d-2) |
| [引理 D.3](QFT.pdf#page=30) | 字母表拆分的因式分解 | [`lemma_D_3`](../FourierSchur/SchurTransform/TrimmingCost.lean#L2792) | [5](proofs.md#d-3) |
| [引理 D.4](QFT.pdf#page=30) | 剩余前缀形状的分布 | [`lemma_D_4`](../FourierSchur/QueryCircuits/QueryKeyCost.lean#L998) | [6](proofs.md#d-4) |
| [引理 D.5](QFT.pdf#page=30) | 删除最后一行 | [`lemma_D_5`](../FourierSchur/RowOperations/LastRow.lean#L148) | [3](proofs.md#d-5) |

## 附录 E

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 E.1](QFT.pdf#page=33) | 有限网格 | [`lemma_E_1_approximation`](../FourierSchur/HarmonicAnalysis/HermiteState.lean#L1619) | [8](proofs.md#e-1) |
| [引理 E.2](QFT.pdf#page=34) | 离散占据数编码 | [`image_integral`](../FourierSchur/AlphabetCircuits/DensePair.lean#L2307) | [2](proofs.md#e-2) |
| [引理 E.3](QFT.pdf#page=35) | 有限模剪切 | [`lemma_E_3`](../FourierSchur/CircuitPrimitives/WidthSubset.lean#L2606) | [9](proofs.md#e-3) |

## 附录 F

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 F.1](QFT.pdf#page=36) | 正则化与截断 | [`lemma_F_1_Phi`](../FourierSchur/Interactions/TwistSites.lean#L1657) | [8](proofs.md#f-1) |
| [引理 F.2](QFT.pdf#page=36) | 二元扭转 | [`binary`](../FourierSchur/CircuitPrimitives/SmallAmplify.lean#L1658) | [5](proofs.md#f-2) |
| [引理 F.3](QFT.pdf#page=36) | 两组特征值 | [`lemma_F_3`](../FourierSchur/Interactions/TwistSites.lean#L1073) | [2](proofs.md#f-3) |
| [引理 F.4](QFT.pdf#page=36) | 全纯依赖性 | [`lemma_F_4`](../FourierSchur/Hecke/SuccessiveMeasurements.lean#L1579) | [4](proofs.md#f-4) |
| [引理 F.5](QFT.pdf#page=36) | 集体矩阵范数 | [`lemma_F_5`](../FourierSchur/HarmonicAnalysis/PieriSpectrum.lean#L839) | [1](proofs.md#f-5) |
| [引理 F.6](QFT.pdf#page=37) | 平行移动的交换子 | [`rotations`](../FourierSchur/Interactions/AlphabetTransport.lean#L1543) | [7](proofs.md#f-6) |

## 附录 G

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [定理 G.1](QFT.pdf#page=40) | 短时演化 | [`theorem_G_1_linear`](../FourierSchur/Interactions/AlphabetTransport.lean#L1144) | [2](proofs.md#g-1) |
| [算法 G.1](QFT.pdf#page=41) | 乘积公式外推 | [`theorem_G_1_linear`](../FourierSchur/Interactions/AlphabetTransport.lean#L1144) | [2](proofs.md#algg-1) |
| [引理 G.2](QFT.pdf#page=41) | 多边形抵消 | [`polygon_cancellation`](../FourierSchur/Foundations/PulseOperations.lean#L380) | [1](proofs.md#g-2) |
| [引理 G.3](QFT.pdf#page=42) | 网格乘积的展开 | [`linear_words`](../FourierSchur/SchurTransform/MultisetShuffles.lean#L619) | [3](proofs.md#g-3) |
| [引理 G.4](QFT.pdf#page=42) | 从形式级数到算子 | [`lemma_G_4_linear`](../FourierSchur/CircuitPrimitives/UniformDigitPhase.lean#L2281) | [4](proofs.md#g-4) |

## 附录 H

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [引理 H.1](QFT.pdf#page=45) | 辅助系统的初始矩 | [`h_one_trace`](../FourierSchur/HarmonicAnalysis/HaarGramBound.lean#L2156) | [1](proofs.md#h-1) |

## 附录 I

| 论文 | 主题 | Lean 入口 | 相关证明 |
|---|---|---|---:|
| [命题 I.1](QFT.pdf#page=47) | 归约到集体交换演化 | [`proposition_I_1`](../FourierSchur/CollectiveSwaps/Reduction.lean#L292) | [2](proofs.md#i-1) |
| [推论 I.2](QFT.pdf#page=48) | 集体交换模拟的门数界 | [`corollary_I_2`](../FourierSchur/CollectiveSwaps/GateBounds.lean#L18) | [2](proofs.md#i-2) |

[补充推导](support.md) · [验证方法](verification.md)
