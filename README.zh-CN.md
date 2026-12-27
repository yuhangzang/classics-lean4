<h1 align="center">定理形式化</h1>

<p align="center">
  <a href="./README.md">English</a> · <strong>简体中文</strong>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="定理形式化" width="480">
</p>

用 Lean 4 证明经典著作中的定理，把原著借助图形说明的隐含条件写进证明。

## 肯普连杆定理群的形式化：从直线机构到三等分角

A. B. 肯普（1877）·《怎样画一条直线》

仅凭铰接直杆、不用直尺，能否画出绝对精确的直线，并实现尺规无法完成的三等分角？肯普在 1877 年的讲演中系统展示了波塞利耶直线机构、哈特五杆反演器与八杆三等分角器，但诸多几何非退化前提与转角范围仅靠插图默示。本目录将原书九条核心命题逐条写成 Lean 4 形式命题与机器验证证明，并在独立算例文件中补上了去掉隐含前提后的反例验证。

[逐条对照](ClassicsLean4/Kempe1877/README.zh-CN.md) · [命题](ClassicsLean4/Kempe1877/Statements.lean) · [证明源码](ClassicsLean4/Kempe1877/) · [原著中译](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [中文解读](https://yuhangzang.github.io/zh/blog/math/kempe-1877/) · [英文解读](https://yuhangzang.github.io/blog/math/kempe-1877/)

## 快速开始

```bash
lake exe cache get
lake build
python3 scripts/check_statements.py
```

[数理笔记](https://yuhangzang.github.io/zh/blog/math/) · [译丛](https://yuhangzang.github.io/zh/translations/) · [算法代码复现](https://github.com/yuhangzang/classics-sim/blob/main/README.zh-CN.md)
