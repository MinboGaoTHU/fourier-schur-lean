# Proof modules · 证明模块

[Overview](../README.md) · [中文](../README.zh.md) · [Paper index](correspondence.md) · [论文索引](correspondence.zh.md)

Start with [`QFT.lean`](../QFT.lean) for Theorem 1.1 or [`Solution.lean`](../Solution.lean) for the entire base library. Each directory below contains proof modules. The parallel [reference tree](../Reference/) follows the same paths.

主定理入口是 [`QFT.lean`](../QFT.lean)。下表按数学主题列出基础库。模块可包含多个主题，每个目标只按所在文件计一次。

| Directory · 目录 | Contents | 内容 | Modules | Targets |
| --- | --- | --- | ---: | ---: |
| [MainResults](../FourierSchur/MainResults/) | Theorem 1.1, encodings and recursive construction | 主定理、编码和递归构造 | 5 | 334 |
| [Foundations](../FourierSchur/Foundations/) | Circuit model, error bounds and matrix multiplication exponent | 线路模型、误差与矩阵乘法指数 | 9 | 1,115 |
| [RepresentationTheory](../FourierSchur/RepresentationTheory/) | Young tableaux, unitary branching and Pieri rules | 杨表、酉群分支与 Pieri 规则 | 9 | 673 |
| [Fourier](../FourierSchur/Fourier/) | Fourier circuits and coset decomposition | Fourier 线路与陪集分解 | 5 | 584 |
| [SchurTransform](../FourierSchur/SchurTransform/) | Schur transform and refinement | Schur 变换与细化态 | 8 | 1,423 |
| [Hecke](../FourierSchur/Hecke/) | Hecke algebra and the basis change of Lemma 6.1 | Hecke 代数与引理 6.1 的基变换 | 7 | 893 |
| [MatrixMultiplication](../FourierSchur/MatrixMultiplication/) | Rational rank bound and arithmetic circuits | 有理秩上界与算术线路 | 12 | 716 |
| [TensorPowers](../FourierSchur/TensorPowers/) | Controlled tensor powers | 受控张量幂 | 10 | 646 |
| [Recursion](../FourierSchur/Recursion/) | Recursive Fourier circuit construction | 递归 Fourier 线路 | 100 | 2,812 |
| [RowOperations](../FourierSchur/RowOperations/) | Row cuts, splits and insertion | 行切分与插入 | 13 | 1,909 |
| [Permutations](../FourierSchur/Permutations/) | Permutation preparation and signed transposition | 置换制备和带符号转置 | 5 | 206 |
| [CollectiveSwaps](../FourierSchur/CollectiveSwaps/) | Collective swap simulation and Corollary I.2 | 集体交换模拟和推论 I.2 | 13 | 839 |
| [Interactions](../FourierSchur/Interactions/) | Collective interactions and unitary designs | 集体相互作用与酉设计 | 24 | 3,640 |
| [ExteriorPowers](../FourierSchur/ExteriorPowers/) | Exterior powers, Haar moments and duality | 外幂、Haar 矩和对偶 | 32 | 2,445 |
| [HarmonicAnalysis](../FourierSchur/HarmonicAnalysis/) | Fock space, Hermite functions and Haar analysis | Fock 空间、Hermite 函数与 Haar 分析 | 14 | 2,003 |
| [Gaussian](../FourierSchur/Gaussian/) | Discrete Gaussian state preparation | 离散高斯态制备 | 4 | 740 |
| [Discretization](../FourierSchur/Discretization/) | Grids and cutoff estimates | 网格与截断估计 | 2 | 260 |
| [AlphabetCircuits](../FourierSchur/AlphabetCircuits/) | Alphabet encodings and control registers | 字母表编码和控制寄存器 | 26 | 3,590 |
| [PulseCircuits](../FourierSchur/PulseCircuits/) | Pulses, query wires and vacuum registers | 脉冲、查询布线和真空寄存器 | 71 | 3,488 |
| [PulseGeneration](../FourierSchur/PulseGeneration/) | Digital pulse generation and routing | 数字脉冲的生成和路由 | 32 | 2,420 |
| [SparsePulses](../FourierSchur/SparsePulses/) | Sparse pulse schedules | 稀疏脉冲调度 | 5 | 766 |
| [QueryCircuits](../FourierSchur/QueryCircuits/) | Query keys, sorting and routing | 查询键、排序和路由 | 5 | 890 |
| [Encodings](../FourierSchur/Encodings/) | Rectangular encodings | 矩形编码 | 2 | 383 |
| [Arithmetic](../FourierSchur/Arithmetic/) | Modular arithmetic and conditional probabilities | 模运算和条件概率 | 3 | 603 |
| [CircuitPrimitives](../FourierSchur/CircuitPrimitives/) | Elementary gates and circuit components | 基本门和线路组件 | 19 | 3,262 |
| [CircuitAssembly](../FourierSchur/CircuitAssembly/) | Composing circuits and counting gates | 线路组装和门数计量 | 31 | 1,438 |
| [Workspace](../FourierSchur/Workspace/) | Register allocation and reuse | 寄存器分配和复用 | 7 | 473 |
| [Uniformity](../FourierSchur/Uniformity/) | Classical generation of circuit descriptions | 线路描述的经典生成 | 52 | 6,355 |
| [Synthesis](../FourierSchur/Synthesis/) | Finite libraries and Lemma A.6 | 有限门集与引理 A.6 | 5 | 708 |
| **Total · 合计** | | | **530** | **45,614** |
