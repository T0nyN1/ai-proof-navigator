# AI Proof Navigator（AI 证明导航）

**给 AI 辅助的 Lean 4 证明用的路线图和导航，做成 Claude Code skill。**

证明一道难题，大部分时间都在试错：试一条路，失败了；把一个引理拆开；发现某个引理其实是假的。`ai-proof-navigator` 把这些都存进一张持久的图，再用这张图决定下一步试什么。什么算"已证"只由 Lean 内核说了算。

[English](README.md)

![示例项目证到一半时的看板](docs/images/01_midway_overview.jpg)

## 功能

- **路线图。** 目标、引理和它们之间的推导组成一张 AND/OR 超图：几个前提合起来推出一个结论；同一结论的几条推导互为备选路线；引理可以被多条路线共用。图存在 Lean 项目旁边的 `proofgraph/` 里，会话中断后接着用。
- **失败记忆。** 每次尝试都记下：
  - 结果：卡住、形式化障碍、预算用完、留下子目标、命题为假等；
  - 卡住的目标；
  - 得到的教训。

  再次尝试前必须说清这次和以往有什么不同。半成品证明剩下的子目标自动变成新节点。
- **Lean 说了算。** `pg audit` 编译项目，哪些引理和推导算已证，都从 Lean 重新读出。以下几种情况都会被拦下：
  - 用了 `sorry`；
  - 用了非标准公理，包括 `native_decide`；
  - 偷改了陈述，靠类型指纹发现；
  - 胶水定理的类型不是"前提 → 结论"。

  目标能推出时，它组装出 `Final.lean` 再审一遍。自检覆盖七种作弊。
- **选下一步。** 每个引理有两个数：命题为真的概率，以及为真时一次尝试能证出的概率（Beta 分布）。模型自报的置信度只当先验，用记下的结果更新。反复失败会压低"为真"的估计，并转去找反例。`pg next` 挑"每单位成本让 P(证出目标) 期望提高最多"的动作。这个量用蒙特卡罗在图上估计，所以共用引理能算对，也可以按你设的预算来算。查库、小情形测试、胶水这类廉价动作排在前面。
- **已知结果和自己的进展放在一张图上。** 图里有问题本身、现在能用的业内成果和本地研究，按来源区分。`pg import --list` 从 Markdown 或 JSON 清单批量导入；清单更新而图没跟上时，`pg next` 会提醒。业内已证的定理打分时按已证计算，但不算 Lean 已证。
- **不高估公开难题。** 目标如果是公开难题，凡是单独就能推出它的引理，概率都封顶在接近 0，模型再有把握也没用。把目标换个说法写很多遍，估计值也不会变高。
- **看板。** `pg board` 生成单个离线网页 `proofgraph/BOARD.html`，内容有：
  - 目录和分层路线图，组可以折叠；
  - 路线高亮；
  - 每个命题的详情、路线和尝试记录；
  - 尝试记录页、候选路线页和搜索；
  - 左下角的设置按钮：浅色或深色外观、中英文界面、动效和小地图。

  不需要服务器，不联网。

本 skill 是**战略层**。单个文件里的战术交给 [lean4-skills](https://github.com/cameronfreer/lean4-skills)（`lean4` 插件）和 [lean-lsp-mcp](https://github.com/oOo0oOo/lean-lsp-mcp)；没装的时候直接用 `lake` 编译。

## 安装

需要 [Claude Code](https://claude.com/claude-code)、Python 3.9+，以及通过 [elan](https://github.com/leanprover/elan) 安装的 Lean 4。不需要任何 Python 包。

```bash
git clone https://github.com/T0nyN1/ai-proof-navigator.git
```

```bash
cd ai-proof-navigator && ./install.sh
```

`install.sh` 把目录链接到 `~/.claude/skills/ai-proof-navigator`，然后跑自检。自检在临时目录里建一个只依赖 Lean 核心库的项目，约 30 秒，不联网。`./install.sh --lsp` 会顺带注册 lean-lsp-mcp（需要 `uv`）。`lean4` 插件可选，在 Claude Code 里安装：

```text
/plugin marketplace add cameronfreer/lean4-skills
/plugin install lean4
```

## 使用

在 Lean 项目里对 Claude Code 说"用 ai-proof-navigator 证明 `MyProject.main_theorem`"之类的话。skill 会按下面的步骤做：

1. 先问清可以往哪里写文件，冻结目标陈述，导入已有的定理（`pg init`、`pg audit`、`pg import`）；
2. 循环：`pg next` → 执行动作（检索、测试、尝试、胶水、另找路线）→ `pg log` → `pg audit`；
3. 遇到以下情况停下：`pg audit` 报 `FINAL OK`；预算用完；所有路线都没希望。停下时汇报最好的几条路线和各自卡在哪里。

命令行也可以直接用（`python3 scripts/pg.py --help`），命令一览见英文 README。

## 示例

`examples/odd-sum/` 是一个按脚本运行、由 Lean 真实审计的小例子，目标只依赖 Lean 核心库：1 + 3 + … + (2n−1) = n²。图里有三条路线：

- 归纳法：已证并通过审计；
- 加倍再消去：失败一次后搁置；
- 一个差一错误的递推：小情形测试找到反例，再由 Lean 证否。

用浏览器打开 `examples/odd-sum/BOARD_midway.html` 和 `BOARD.html` 即可。也可以用 `python3 examples/odd-sum/build_demo.py` 重新生成。尝试记录是为演示写好的脚本，所有"已证"都来自 `pg audit`。

## 效果如何

目前**只有模拟证据**：在合成的证明图上做，图里有相关失败、假引理和成本误差（见 `references/scoring.md` 第 8–9 节、`references/algorithm_exploration.md`）。

- 利用路线结构的策略，比"挑模型最有把握的引理"多证出约 20 到 27 个百分点（四类图平均，35–43% 对 15%）。
- 默认策略（每单位成本的 P(根) 期望提升）在试过的策略里最好，胜过 Thompson 抽样、"最好路线先败先试"和 LEVER 式成本最小化。LEVER 式策略是我们自己写的近似，不是 LEVER 本身。
- 要是知道真实难度，还能再高约 21 个百分点。余量主要在获取信息（测试、证否、独立评审），不在选向公式。

还没有在真实 Lean 目标上做过对照，这些数字只算设计依据，不是基准成绩。

## 相关工作

带失败记忆的引理图如今很常见，例如 HyperTree Proof Search、Aristotle、Goedel-Architect、LEVER、CoCo-Prover、Maestro。定性地区分"命题为假"和"太难证"也很常见。

本项目的做法是一个组合：

- 每个引理有两个数，反复失败按贝叶斯公式压低"为真"的估计；
- 按蒙特卡罗估计的"P(根) 提升 ÷ 成本"选下一步，能正确处理共用引理；
- 模型置信度只当先验；
- 是否已证只由 Lean 审计决定。

其中每一件都有先例。截至 2026 年 12 月，我们没有在 LLM 证明代理里见到这个组合。这是一个工具，不声称是新算法。

## 现状和局限

- 版本 0.3.1，在 Lean 核心库上做过端到端自检，共 27 项。0.2 的图可以直接用，`pg migrate` 补上新字段。导入功能在一个 Mathlib 项目上只读跑过。在大型 Mathlib 项目上完整跑 `pg audit` 的经验还不多。
- `refuted`（已证否）是手工标的。skill 要求 Claude 先在 Lean 里证出否定，但 `pg set` 不检查这一点。
- 文献里的结论（`cited`；还不打算依赖的用 `external`）不算已证。依赖它的路线不能完成目标；想要条件定理，需要自己把假设写进陈述。
- 一个引理是不是和公开难题一样难，主要靠你或模型判断。只有 Lean 已验证"单独就够"的引理会自动识别。
- 默认全部是英文。看板和 `ROUTEMAP.md` 也有中文界面：在看板的设置里切换，或用 `pg init --lang zh` 给整个项目设定。你自己写的陈述和笔记不会被翻译。`references/algorithm_exploration.md` 是一份较长中文笔记的英文精简版。
- `pg audit` 会运行 `lake build`，并在你指定的模块前缀下写桩文件。动已有项目之前，skill 会先问你。

## 许可

MIT，见 [LICENSE](LICENSE)。lean4-skills 和 lean-lsp-mcp 是独立项目，各有各的许可，本仓库不包含它们的代码。
