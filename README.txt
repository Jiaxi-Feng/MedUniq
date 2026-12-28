Medvedev 逻辑研究档案
2026 年 12 月 28 日

请先完整解压到一个较短的目录，再打开 START.html。所有文稿和提要均可离线阅读。无需安装 Python 或 TeX。浏览器禁用脚本时，仍可用页内查找检索全部文稿。只想阅读现行稿时，请打开 01_Paper/Medvedev_Uniqueness.pdf。

建议的阅读顺序
==============

1　查看现行稿
   01_Paper/Medvedev_Uniqueness.pdf
   第 5–7 页陈述主定理、扩张定理和证明结构。第 32–33 页的命题 10.5 给出固定的分离公式。第 37 页说明研究中如何使用 AI。
   今后请编辑 01_Paper/Medvedev_Uniqueness/main.tex 及其子文件。同名 ZIP 是可独立编译的 LaTeX 源码包。

2　了解研究过程
   02_Review/Research-History.md
   英文研究史 Human Guidance and the Development of the Proof 记录了从 2026 年 11 月 23 日至 12 月 28 日的研究经过。文中链接指向相应札记和现行稿的论证。

   02_Review/Research-Retrospective.pdf
   六页中文研究复盘，另有可编辑的同名 Markdown 文件。第 1、4 页对照第 55 篇末尾的缺口与第 58 篇的解决方式。第 5 页说明哪些自由代数结论已有满足假设的例子。第 6 页总结何时保留引理、何时更换研究目标。

3　逐条检查论证
   02_Review/Proof-guide.md
   核读清单和中文复盘沿用第 58 篇整合稿（01_Paper/nonuniqueness.pdf，23 页）的编号和页码。清单按定理编号列出假设、依赖和反例方向。计算记录在 04_Code/verification.txt。有限计算仅核查特定实例。原有各稿作为历史研究材料保存，本次整理没有逐篇重新证明所有结论，也不构成外部同行评议。

4　追溯过程
   START.html 提供 196 组历史文稿的 PDF 和 TeX 索引。后期 58 组各有中文提要，其余 138 组为早期文稿。现行稿单列于首页。02_Review/Catalogue.csv 可在表格软件中打开，相对路径均从本档案根目录算起。
   新增稿用 01 至 58 编号，CSV 中加 N 前缀以保留前导零。早期稿保留 A001 至 A139 的原编号，其中 A006 空缺。编号是本档案的阅读顺序，不表示发表顺序。

版本说明
========

第 55 篇　admissible-implications　一步扩张与反映。第 9 页保留了当时尚缺的论证。
第 56 篇　second-logic　　　　　　早期非唯一性证明，采用程序与输出的编码。
第 57 篇　finite-diagonal　　　　 以有限公式树替代程序编码，沿用第 56 篇的部分准备工作。
第 58 篇　nonuniqueness　　　　　英文整合稿，保留早期页码与命题编号。其命题 10.4 对应现行稿的命题 10.5。

第 56 篇与第 58 篇的英文标题相同，请按文件名、篇幅和编号区分。现行稿题为 Medvedev Logic Is Not the Unique Structurally Complete Intermediate Logic with the Disjunction Property。早期稿中“尚未解决”或“若存在严格子逻辑”等字样保留当时语境。主稿给出的是研究论证，尚未解决其中极大选择 Hmax 的有限模型性质。

目录说明
========

01_Paper     现行稿的 PDF、源码目录、源码 ZIP，以及第 58 篇的 PDF 和单文件 TeX。现行稿使用 pdfLaTeX 和 Biber。在源码目录运行 latexmk -pdf -bibtex main.tex 可完整编译。
02_Review    英文研究史、中文复盘及其可编辑文本、核读清单与文稿索引。
03_Notes     其余 57 组新增文稿，按见证转移、纤维、覆盖、统一化、逐轮筛选、自由代数和对角构造分为七组。
04_Code      新增研究的 31 个检查或构造脚本、5 个 JSON 文件、复现说明与实际运行记录。
05_Earlier   138 组 PDF 和 TeX、3 份旧指南及 1 个早期脚本，另收录用户提供的研究路线建议。早期脚本不在本次重跑的 31 个脚本内。
06_Original  从 The Logic of Logical Necessity.zip 中筛选出的 Med Uniq 研究资料。沿用原文件名。File-list.csv 列出全部 1,943 个非目录条目的路径、字节数、CRC32 和已单独收录的文件位置。

来源与核对
==========

筛选后压缩包大小为 322,749,573 字节。
SHA-256 为 a479cc2a077594e0cce6bebed37499f5dde256eada529d7d6b48fa5fde128575。
包内保留的文件均与筛选前逐字节相同。05_Earlier 中 138 组 PDF 和 TeX、3 份旧指南及 1 个脚本与压缩包内的 280 个对应文件完全一致。

与原包同名的三份单独附件 ml-right-antecedents.tex、ml-nullary.tex、ml-five-points.tex 均已逐字节对照，内容一致，只列一份。

05_Earlier/research-proposal.md 节录了与本项目相关的路线建议。建议稿另引 ml-all-covers.md 第 160 行，该文件未在收到的原包或工作区中找到，已在原处标注。旧稿引用的外部论文、网页或未随附文档不一定能离线打开。

完整性
======

根目录下的 SHA256SUMS.txt 列出所有研究资料及其校验值，不含清单自身与系统生成的隐藏文件。可选地在解压后的本目录执行 python -B VERIFY.py，逐个校验内容。校验脚本仅读取文件，不展开原包，不调用研究脚本，不联网。若编辑源码或复盘，建议保留一份原始归档以便比较。
