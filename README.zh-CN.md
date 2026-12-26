<h1 align="center">经典定理的 Lean 4 形式化</h1>

<p align="center">
  <a href="./README.md">English</a> · <strong>简体中文</strong>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="定理形式化" width="480">
</p>

用 Lean 4 证明经典著作中的定理，把原著借助图形说明的隐含条件写进证明。

## F001 · 直线运动与角三等分的连杆定理

A. B. 肯普（1877）·《怎样画一条直线》

两种直线机构的共同依据是**圆反演定理**。经过反演中心的圆，去掉反演中心后，其反演像是一条直线。

- **波塞利耶–利普金连杆的精确直线运动定理**　设两种杆长为 $L > r$。输入点 $C$ 与描迹点 $P$ 满足 $OC \cdot OP = L^2 - r^2$。当 $C$ 沿经过固定支点 $O$ 的圆运动且 $C \ne O$ 时，$P$ 始终落在一条固定直线上。
- **哈特四杆机构的精确反演定理**　设两种杆长为 $a < b$，各杆上的取点比例为 $0 < t < 1$。交叉四杆机构使输入点和输出点关于同一个圆互为反演点，反演半径 $R$ 满足 $R^2 = t(1-t)(b^2-a^2)$。
- **肯普三等分角连杆的精确性定理**　嵌套连杆使相邻射线之间的有向转角相等。若每步转角 $\theta$ 满足 $0 < |\theta| < 60^\circ$，中间两条射线就恰好三等分首尾射线的较小夹角。

[逐条对照](ClassicsLean4/Kempe1877/README.zh-CN.md) · [命题](ClassicsLean4/Kempe1877/Statements.lean) · [证明源码](ClassicsLean4/Kempe1877/) · [原著中译](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [中文解读](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/) · [英文解读](https://yuhangzang.github.io/translations/formalization/kempe-1877/)

## 快速开始

```bash
lake exe cache get
lake build
python3 scripts/check_statements.py
```

[译丛](https://yuhangzang.github.io/zh/translations/) · [经典算法与仿真](https://github.com/yuhangzang/classics-sim/blob/main/README.zh-CN.md)
