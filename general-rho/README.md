# 四点周期递推在可变上界下的锐常数

设 $0<\rho<1$，$0<q_i\le\rho$，下标按模四取值。令 $p_i+q_i p_{i+1}=1-q_i$，$D=\sum_i((1-q_i)/(1+q_i)-p_i)$，$R=\sum_i(q_i-q_{i+1})^2$。在四个因子独立变化时，

$$
\inf_{R>0}\frac{D}{R}
=\frac{1-\rho}{(1+\rho)^3(1+\rho^2)}.
$$

每个非恒定构形的商都严格大于右端。取 $q=(\rho,\rho,s,s)$ 并令 $s\uparrow\rho$，即可任意逼近它。取 $\rho=1/2$ 得 $16/135$。证明给出从原递推消元、全部实数构形的覆盖、严格性和锐性见证，并列出模型与固定上界结果的出处。[通式证明与原始文献](proof.md) · [原递推出处，第 3 节](https://github.com/gamehhh7/alternating-chain-stability/blob/3a7012e285a7482a9caadc5130cc21bbe8057172/paper-zh.md) · [半参数基线](https://github.com/jiegegit/four-cycle-global-16-over-135/blob/53857514870bdb6e40c827c78d73b0de7501e105/README.md)

## 复现全域下界

在本目录打开 Linux 终端或 Windows PowerShell，使用 Node.js 的内置模块运行下列命令。实测版本为 Node.js 24.22.1。

```sh
node ./verify-lower.cjs
node ./independent-check.cjs
```

两个命令均应以状态码 0 退出并输出 `PASS`。第一份证书核对 12 个区域、32 组 AM–GM 配额和每个区域的严格项。第二份证书使用另一种消元，将同一多重集的最小值归约到一种循环顺序，用大整数平衡进位恢复两个区域的全部系数。预期正系数个数依次为 2241 和 9034。[12 区域整数检查器](verify-lower.cjs) · [两区域整数检查器](independent-check.cjs)

## 复现 Lean 核验

需要 Git、Lean 4.36.0，以及含已编译依赖的 Mathlib v4.36.0 Git 检出目录。使用标准 Lake 目录布局，其中 Mathlib 和各依赖的 `.olean` 分别位于各自的 `.lake/build/lib/lean`。启动器读取 Mathlib 的 Git 提交和编译器版本，将库路径传给本次 Lean 子进程，可离线重复运行。[Mathlib 固定版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) · [跨平台启动器](verify-lean.cjs)

将 `MATHLIB` 设为上述 Mathlib 检出目录，将 `LEAN` 设为对应的 Lean 可执行文件路径。两者也可直接作为位置参数传入。以下命令均从本目录运行。

**Linux（sh / bash）**

```sh
node ./verify-lean.cjs "$MATHLIB" "$LEAN"
```

**Windows（PowerShell）**

```powershell
node ./verify-lean.cjs "$env:MATHLIB" "$env:LEAN"
```

预期退出码为 0。两份源码合计打印 14 条公理依赖，每条均只列出 `propext`、`Classical.choice`、`Quot.sound`。上述流程已在 Windows 用所列版本实跑。

| 核验对象 | 结论 |
|---|---|
| [Bridge.lean](Bridge.lean) | 从四条原递推和 $D,R$ 导出清分母恒等式。在 $R>0$ 的合法域上，`FourRhoBridge.certificate_pos_iff` 把多项式严格正性与原商的严格下界联系起来。 |
| [Witness.lean](Witness.lean) | 证明见证闭合、精确商、单侧极限、任意精度逼近及下确界上界。给出 $f(1/2)=16/135$。`FourRho.infimum_eq_of_lower` 的显式前提是全域下界。 |

上述前提由证明中的实数域论证和两份精确整数证书给出。全域系数正性的计算在 Lean 内核之外完成。
