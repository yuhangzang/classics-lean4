<h1 align="center">经典定理的 Lean 4 形式化</h1>

<p align="center">
  <a href="./README.md">English</a> · <strong>简体中文</strong>
</p>

<p align="center">
  <img src="assets/cover.svg" alt="定理形式化" width="480">
</p>

用 Lean 4 证明经典著作中的定理，把原著借助图形说明的隐含条件写进证明。

## F001 · A. B. 肯普（1877）

我们用圆反演证明，《怎样画一条直线》中的波塞利耶–利普金连杆和哈特连杆都能画出精确的直线。

肯普的三等分角连杆有个容易忽略的细节。沿同一方向连续转三次，每次转 90°，首尾两条射线的较小夹角却只有 90°。要让中间两条射线三等分这个较小夹角，证明中要求每次转过的角度相等且严格介于 0° 和 60° 之间。顺时针和逆时针两种情形都成立。

[证明源码](ClassicsLean4/Kempe1877/) · [原著中译](https://yuhangzang.github.io/zh/translations/kempe-straight-line-1877/) · [中文解读](https://yuhangzang.github.io/zh/translations/formalization/kempe-1877/) · [英文解读](https://yuhangzang.github.io/translations/formalization/kempe-1877/)

## 快速开始

```bash
lake exe cache get
lake build
```

[译丛](https://yuhangzang.github.io/zh/translations/) · [经典算法与仿真](https://github.com/yuhangzang/classics-sim/blob/main/README.zh-CN.md)
