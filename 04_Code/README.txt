有限计算与实例复现
2026 年 12 月 28 日

本目录随新增文稿收录 29 个研究脚本，另有 2 个用于英文主稿的实例检查脚本。每个文件与文稿的对应关系见上一级 02_Review/Catalogue.csv。05_Earlier 中另存原包的历史脚本，未列入下面的检查。

运行环境
========

本次核查使用 Windows、Python 3.12.14 和 NumPy 2.3.5。可先把整个 04_Code 复制到单独的工作目录。请保留各脚本的相对位置并启用断言。不要使用 python -O 或 -OO。

只有 check_binary_input.py 和 check_multiplicative_input.py 使用 NumPy。其余脚本使用 Python 标准库及同目录模块。check_regions.py 引用 check_downsets.py。graph_kernels.py 引用 graph_unifiers.py 和 row_unifiers.py。

英文主稿的有限实例
==================

在本目录中执行

    python -B review_formula.py
    python -B review_three_vertices.py

第一项用位集合表示非空团队，按持久赋值计算直觉主义蕴涵。先以 p → • 的模板检查一个 2,047 点的例子和一个重复标记的 4,095 点例子。随后用 13 个模板、130 组数据赋值核查校验条件及读回结果，其中 35 组出现预期反例。

第二项在三个数据顶点上运行 126 个实例，涉及普通字母、带帽字母、重复标记及各类标签。113 个 negative 指 Ω 为假的情形，这些情形触发读回检验。另有一次特意安排的保留字母冲突，程序确认它被拒绝。

两个脚本检查有限模板、指定赋值下的 35 条合取项、公式描述和反例读回。它们没有枚举任意单纯形的全部持久赋值，也没有对超限迭代或整个主定理作机器证明。精确论证见主稿第 8–10 节。

阶段稿脚本
==========

以 check_ 开头的脚本和 one_letter_changes.py 均可直接以 python -B 后接文件名运行。下列五个脚本提供单独的测试开关。

    python -B fixed_premise.py --self-test
    python -B row_unifiers.py --self-test
    python -B binary_witnesses.py --self-test
    python -B graph_unifiers.py --test
    python -B graph_kernels.py --test

例如 check_facets.py 关联第 49 篇关于蕴涵深度的构造。第 46 篇的五点局部反例使用 check_five_point.py。第 55 篇的一步扩张有 check_admissible_implications.py 配套。

JSON 样例
=========

example_wang.json 是输入，边的次序为西、东、南、北。其余四个 JSON 保存由公式或图构造得到的有向无环图。下面的命令使用不同的输出名，以免覆盖归档原件。

    python -B fixed_premise.py --tiles example_wang.json --output rerun_fixed.json
    python -B binary_witnesses.py --tiles example_wang.json --output rerun_binary.json
    python -B graph_unifiers.py --vertices 5 --edges 12 23 34 45 51 --out rerun_cycle.json
    python -B graph_kernels.py --vertices 2 --complete --out rerun_kernel.json

四个输出依次与 example_wang_formula.json、binary_wang.json、graph_cycle5.json、kernel_2.json 比较。本次在独立临时目录生成，按解析后的 JSON 数据逐项比较，四项一致。verification.txt 保存检查命令和实际输出。31 个脚本均正常结束，日志中的 Exit code = 0 表示程序正常退出。
