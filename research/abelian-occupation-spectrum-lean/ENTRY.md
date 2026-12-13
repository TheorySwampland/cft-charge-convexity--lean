# 阿贝尔荷约束下的占据谱与有符号加权卷积

[工程与恢复说明](output/README.md) · [中文主定理](output/result.zh.md) · [最小普适单位](output/uniform.zh.md) · [逐剩余类凸性](output/interval/result.zh.md) · [证明映射](output/map.md) · [核验状态](work/STATE.md)

## 任务

### 形式化目标

按[独立复核](input/charge-update.md)的 Discrete Spectrum 与 Lean Scope 实现[阿贝尔荷约束下的占据谱和有符号加权卷积](input/statement.md)。保留[原文版本](input/README.md)。证明所有正倍数有态，并对同一显式单位的每一对正倍数证明超可加性。涵盖费米有限子集最小化、非唯一标签分解与核上整荷。另区分对角字符作用下的实际不变量和一般紧群结论。

[Atlas #93](input/atlas.md) 是背景。完整相互作用 CFT 不在本单元的形式化范围内。[题面审核](input/comparator.md)没有给出忠实的全题 Comparator 声明。

### 已有材料

由[当前状态](work/STATE.md)接续。原加权卷积见 [Product spectrum](input/product-spectrum.md)，紧群稿见 [compact.md](input/compact.md)。查重与复用依据见[源码记录](work/upstream.md)。

### 资源和权限

* 仅在本单元内写入，读取相关研究原稿、上游工程及本机缓存。允许查阅公开资料。保留原私有仓同步，按批次只提交本单元，不推送或发布。
* 本机共享 M2 八核和 24 GiB，优先复用锁定的 Mathlib 及 Lake overrides。优先 Ising 全律唯一性。推迟大批次和整套重放。确需的短编译与交付验收在各自工作目录以 `/usr/bin/nice -n 12 /usr/bin/env LEAN_NUM_THREADS=1` 为命令前缀，逐项进行。

## 证明推进

围绕目标定理补齐关键缺口，复用适用的证明和库。开始大型实现前，先查找已有的形式化结果，核对其实际声明和假设。日常采用增量构建、复用编译结果。全程不使用额外公理、占位证明或含目标占位的题面依赖。

未完成的 Lean 草稿、辅助程序和必要数据保存在 `draft/`。在 [work/STATE.md](work/STATE.md) 记录当前进展、剩余条件及材料用途，方便后续接续工作。

## 交付

正式项目放在 [output/](output/)，交付前确认构建通过。随附必要源码、第三方代码出处与许可、工具链和依赖版本及独立恢复说明。原稿、陈述和采用版本保存在 [input/](input/)。

保留主定理完整 Lean 类型，含隐式参数与类型类参数。列明自定义概念、假设、与原稿的对应关系和实际公理依赖。由 Owner 核对陈述，由 Lean 核验源码。

### 恢复入口

稿件采用的主入口固定于本仓 `7391981292ad284694132e6e622af849b16a138d` 的本单元 `output/`。该版 40 模块、1021 个声明的[核验日志](output/audit/lean.txt)保留不变。后续增加[可选入口](output/Occupation/Interval.lean)，其 8 模块、131 个声明的[独立日志](output/interval/lean.txt)单列。两组证明共享工具链与 Mathlib。无需把缓存纳入源码包。

## 旧路径

`input/` 保留读取时的原样，不随路径迁移改写；其中 research-discussion 的 `zoo/lean/` 已撤销，现为 research-task 的 `task/research-swarm/lean/`。记录中的全机锁（`ising.lock`、`analysis.lock`、`proof.lock`）是 2026-12-12 的临时安排，已撤销，编译与核验不再加全机锁。
