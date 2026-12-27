<h1 align="center">定理形式化</h1>

<p align="center">
  <a href="./README.md">English</a> · <strong>简体中文</strong>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="定理形式化" width="480">
</p>

用 Lean 4 证明经典著作中的定理，把原著借助图形或代数约分默示的隐含条件写进证明。

## 克鲁帕—德马聚尔桥梁的形式化：从核点六次式到本质矩阵三次方程

E. 克鲁帕（1913）·《从两幅已知内参的透视图测定三维物体》与 M. 德马聚尔（1988）·《关于两个三维重建问题》

克鲁帕 1913 年求解标定相机五点问题的两条核点六次曲线，与德马聚尔 1988 年的本质矩阵九个三次方程在哪些代数条件下能够双向推导？本目录以伴随矩阵替代相机标架求逆，在任意交换环上给出零除法的 `2 × 2` Gram 矩阵与德马聚尔三次分解定理，给出保证各步推导成立的充分条件并用包含二元域 `𝔽₂` 在内的四组机器验证反例展示删去条件时的失效边界，同时完成 1990 年十次式 10 个互异实根与标定场景 10 个复本质矩阵代表解唯一覆盖（`∃! i`）的机器认证。

[逐条对照](ClassicsLean4/KruppaDemazure/README.zh-CN.md) · [命题](ClassicsLean4/KruppaDemazure/Statements.lean) · [证明源码](ClassicsLean4/KruppaDemazure/) · [原著中译](https://yuhangzang.github.io/zh/translations/kruppa-1913/) · [中文解读](https://yuhangzang.github.io/zh/blog/math/kruppa-demazure/) · [英文解读](https://yuhangzang.github.io/blog/math/kruppa-demazure/)

## 肯普连杆定理群的形式化：从直线机构到三等分角

A. B. 肯普（1877）·《怎样画一条直线》

仅凭铰接直杆、不用直尺，能否画出绝对精确的直线，并实现尺规无法完成的三等分角？肯普在 1877 年的讲演中系统展示了波塞利耶直线机构、哈特五杆反演器与八杆三等分角器，但诸多几何非退化前提与转角范围仅靠插图默示。本目录将原书九条核心命题逐条写成 Lean 4 形式命题与机器验证证明，并在独立算例文件中补上了去掉隐含前提后的反例验证。

[逐条对照](ClassicsLean4/Kempe1877/README.zh-CN.md) · [命题](ClassicsLean4/Kempe1877/Statements.lean) · [证明源码](ClassicsLean4/Kempe1877/) · [原著中译](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [中文解读](https://yuhangzang.github.io/zh/blog/math/kempe-1877/) · [英文解读](https://yuhangzang.github.io/blog/math/kempe-1877/)

## 快速开始

```bash
lake exe cache get
lake build
python3 scripts/check_statements.py
python3 scripts/verify_kruppa_certificates.py
```

[数理笔记](https://yuhangzang.github.io/zh/blog/math/) · [译丛](https://yuhangzang.github.io/zh/translations/) · [算法代码复现](https://github.com/yuhangzang/classics-sim/blob/main/README.zh-CN.md)
