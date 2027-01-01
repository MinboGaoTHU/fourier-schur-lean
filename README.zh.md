# 利用矩阵乘法实现对称群上的量子 Fourier 变换

[English](README.md) · 中文

[论文原文（50 页）](docs/QFT.pdf) · [论文与 Lean 对照表](docs/correspondence.zh.md) · [按编号查证明](docs/proofs.md) · [按主题查模块](docs/modules.md) · [验证说明](docs/verification.md)

本库用 Lean 4 证明对称群上的量子 Fourier 变换与量子 Schur 变换的门数上界，并给出它们与有理数域上矩阵乘法指数的关系。可以从 [主定理 1.1 的完整陈述](QFT.lean#L17-L22) 开始，也可以在[对照表](docs/correspondence.zh.md)中按论文编号查找全部 82 个条目。

## 主定理 1.1

令 [$\omega$ 为有理数域上的矩阵乘法指数](FourierSchur/Foundations/MatrixMultiplication.lean#L530-L539)。固定 $\tau>\omega$，取 $n,d\ge 2$、$w\ge 1$ 和 $0<\varepsilon<1$。[论文第 1–2 页](docs/QFT.pdf#page=1)给出以下四条门数界。表中省去了共同因子 $C\log^c(2n/\varepsilon)$，其中正常数 $C,c$ 可以依赖于 $\tau$。

| 变换 | 省略共同因子后的门数上界 | Lean 定义 |
| --- | --- | --- |
| Young 正交基下的 $S_n$ 上量子 Fourier 变换 | $n^{\tau/2}$ | [`full`](FourierSchur/Foundations/GateBounds.lean#L584) |
| Fourier 支撑限制在至多 $w$ 列的杨图上 | $n\min(w,\sqrt n)^{\tau-2}$ | [`narrow`](FourierSchur/Foundations/GateBounds.lean#L586-L587) |
| Fourier 支撑限制在至多 $w$ 行的杨图上 | $n\min(w,\sqrt n)^{\tau-2}$ | [`short`](FourierSchur/Foundations/GateBounds.lean#L589-L590) |
| Gelfand–Tsetlin 基下的 Schur 变换 | $n\lceil\log_2 d\rceil+n\min(d,\sqrt n)^{\tau-2}$ | [`schur`](FourierSchur/Foundations/GateBounds.lean#L592-L596) |

[`Task.both`](FourierSchur/Foundations/GateBounds.lean#L545-L549) 对同一条线路及其伴随线路给出误差保证，范数计入辅助寄存器。[`Bounds`](FourierSchur/Foundations/GateBounds.lean#L638-L642) 把四条界合在一起。[引理 8.3](FourierSchur/MatrixMultiplication/RationalRank.lean#L326-L334) 证明 $\omega\le 9/4$，由此对任意 $\eta>0$ 得到[具体指数](FourierSchur/MainResults/Theorem.lean#L914-L930) $9/8+\eta$ 和 $1/4+\eta$。

### 怎么读主定理的证明

1. [`Main.data` 与 `Main.Theorem_1_1`](FourierSchur/MainResults/TransformDefinitions.lean#L1069-L1077) 固定表示和寄存器编码。[`Uniform.statement`](FourierSchur/Uniformity/GeneratedCircuits.lean#L2280-L2300) 用整数表示精度的倒数，要求线路和伴随线路都能统一生成。
2. [`Main.theorem_1_1`](FourierSchur/MainResults/Theorem.lean#L887-L894) 选取中间指数，应用 [`dyadic_gap` 与 `ascend`](FourierSchur/MainResults/Theorem.lean#L837-L876)，证明统一生成和门数界。
3. [`Main.paper_instances`](FourierSchur/MainResults/Theorem.lean#L910-L912) 给出误差上限为 $1/10$ 的实数精度版本。[`Paper.theorem_1_1`](QFT.lean#L17) 保留统一生成的结论，取内部精度 $\varepsilon/10$ 并放大共同常数，将结论扩展到论文中的整个区间 $0<\varepsilon<1$。

其他常用入口包括[引理 6.1 的 Hecke 基变换](FourierSchur/Hecke/BasisChange.lean#L3382-L3386)、[共享设备](FourierSchur/Hecke/BasisChange.lean#L3434)和[引理 A.6 的有限门集综合](FourierSchur/Synthesis/UniformSynthesis.lean#L3389-L3392)。A.6 明确要求[固定库门可高效计算](FourierSchur/Synthesis/EffectiveLibrary.lean#L1075-L1081)，并使用[一个额外的辅助量子比特](FourierSchur/Synthesis/EffectiveLibrary.lean#L1109-L1127)。[推论 I.2](FourierSchur/CollectiveSwaps/GateBounds.lean#L18-L25) 保留论文中的集体交换模拟假设，主定理 1.1 无此假设。

## 本地验证

**2027-01-01（UTC），Lean 4.33.1 全量验证通过。** [`bash reproduce.sh all`](verification/recorded/All.log) 以退出码 0 结束。[基础库](verification/recorded/BaseCLI.log)和[论文入口](verification/recorded/Paper.log)的 Comparator 检查合计覆盖 **45,615 个不同目标**，包括主定理 1.1。基础库 45,614 条公理依赖记录逐项匹配。[模块重放](verification/recorded/Replay.log)和[从空环境开始的内核重放](verification/recorded/ClosedKernel.log)均通过。

离线检查只需 Bash 和 Python 3.9 或更高版本。运行 Lean 还需安装 Git 和 [elan](https://github.com/leanprover/elan)。仓库固定了 Lean 版本和 [Mathlib 提交](lake-manifest.json#L6-L14)。首次构建要联网下载依赖，耗时较长。

```bash
bash reproduce.sh integrity
bash reproduce.sh sample
bash reproduce.sh quick
```

`integrity` 检查文件哈希、导入关系和索引。`sample` 编译并核验包含引理 8.3 的 1,470 个目标。`quick` 编译主定理、显示陈述并检查所依赖的公理。也可以在 Lean 中直接查看。

```lean
import QFT

#check FourierSchur.Paper.theorem_1_1
#print axioms FourierSchur.Paper.theorem_1_1
```

| 验证范围 | 命令 |
| --- | --- |
| 独立运行 Comparator，验证主定理和相关声明 | `bash reproduce.sh paper` |
| 重算并核对基础库逐项公理报告 | `bash reproduce.sh axioms` |
| 比较基础库的两套声明并重放证明模块 | `bash reproduce.sh replay` |
| 从空环境重放基础库目标的完整依赖 | `bash reproduce.sh closed` |
| 依次运行基础库的 11 批独立 Comparator | `bash reproduce.sh cli` |
| 顺序执行全量检查 | `bash reproduce.sh all` |

运行 Comparator 前请先看[环境与隔离说明](docs/verification.md)。[验收记录](verification/recorded/results.json)覆盖 [29 个主题](docs/modules.md)下的 530 个证明模块。[论文入口配置](verification/paper.json)新增 1 个定理并复查 11 个基础目标。[`Reference/`](Reference/) 和 [`QFTChallenge.lean`](QFTChallenge.lean) 是供 Comparator 比较的参考陈述，特意保留了 `sorry`。证明模块不导入这些参考陈述。

## 目录

- [论文对照表](docs/correspondence.zh.md)列出 69 条数学结果、10 个算法和 3 个定义。[详细索引](docs/proofs.md)和[辅助结果](docs/support.md)列出相关引理。[机器可读表格](verification/paper.tsv)保留完整声明名。
- [`QFT.lean`](QFT.lean) 导入主定理，[`Solution.lean`](Solution.lean) 导入 [`FourierSchur/`](FourierSchur/) 下的全部基础证明。[`targets.tsv`](verification/targets.tsv) 记录每个目标的文件名、行号、批次与公理依赖。
- [`verification/`](verification/) 存放验证器、配置和记录。[`tools/`](tools/PROVENANCE.md) 固定验证工具版本。[`Vendor/`](Vendor/README.md) 包含引理 8.3 用到的多项式打包证明。

## 许可

[MIT 许可证](LICENSE)仅适用于本项目原创代码和文档。论文不在授权范围内。第三方代码沿用[各自的许可](THIRD_PARTY_NOTICES.md)。
