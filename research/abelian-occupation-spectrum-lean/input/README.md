# 输入

按文件原样保留，文内相对链接仍以原仓为基准。各文件的 SHA-256 见 [SHA256](SHA256)，从单元根目录用 `shasum -a 256 -c input/SHA256` 核对。[独立陈述](statement.md)给出本单元的数学目标。

* [charge-update.md](charge-update.md) 为 2026-12-12 本机独立复核快照，原路径 `research-discussion/zoo/lean/review/charge-update.md`，采用其对象、量词与回归例。该临时交流文件按内容哈希固定。
* [product-spectrum.md](product-spectrum.md) 为 cft-charge-convexity 仓库 `31d7ca168067b994ddb8f9cbd3a9fa31449b59de` 的 `research/cft-weak-charge-superadditivity/work/product-spectrum.md`，采用 Strong factor closure、Free matter application 及适用边界。
* [compact.md](compact.md) 为 `research-atlas-cache` 的 `2b73a713d7c90aa2cedcfd7ee70db6b8a544a82b`、`problem/0093-cft-weak-charge-superadditivity/attempt/20261211-charge-frontier-atlas-93/compact.md`。采用其显式分块和对角化约束下的最低谱。非阿贝尔表示论与 CFT 识别没有作为已证 Lean 输入。
* [atlas.md](atlas.md) 为 `research-atlas-comparator` 的 `72201c4d1bb22ac9b06ba920b9ca0e5daf6e3c9b`、`problem/0093-cft-weak-charge-superadditivity/source/entry.md`。[审核说明](comparator.md)为同仓 `e9f369ec3c7d63978e6af2a16a0481c44c794d27` 下相应的 `statement.md`。只用于划定范围。文中 `yuriever/pure-yang-mills--assessment--yangmillsgroup` 的地址自 2026-12-22 起不再使用，旧副本删除后失效，没有重定向；为保持 SHA-256 不变，原文不改，请到上游 [yang-mills-group/YM](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/provenance/osreconstruction/Specification/Wightman.lean#L196) 查看同一提交。
* [upstream/](upstream/) 保存复用所涉原文。出处、许可和适配记录见 [work/upstream.md](../work/upstream.md)。含 OpenAI 的选择引理及原始分块、Google DeepMind 的 Davenport、Sylvester–Znám 与一元离散凸性源码、TauCeti 的四份 ℓᵖ 源码。交付工程仅引入[列明的部分](../output/vendor/README.md)。
