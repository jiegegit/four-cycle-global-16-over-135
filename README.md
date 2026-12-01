# 四点闭链：全域最优常数 16/135

> **一般上限：** 四点闭链在任意 $0<\rho<1$ 下的全域锐常数，见[通式证明与复现材料](general-rho/README.md)。下文保留原来的 $\rho=1/2$ 专项证明。

在原问题中，下标按模四，0<q_i≤1/2，p_i+q_i p_(i+1)=1−q_i，t_i=(1−q_i)/(1+q_i)，D=Σ(t_i−p_i)，R=Σ(q_i−q_(i+1))²。结论：若 R>0，则 D/R>16/135，但全域下确界恰为 16/135。这不是对其他 ρ 或周期的结论。

## 全域下界：用精确整数展开验证的代数证书

任取 L>0，写 A_i=L q_i，P_i=L+A_i，M_i=L−A_i，F=L⁴−∏A_i，U=∏P_i。F 与 U 严格正。将四条递推依次代回第一条得到：

- B_i=Σ_{k=0}^3 (−1)^k L^(3−k) M_(i+k) ∏_{j=0}^{k−1} A_(i+j)，且 p_i=B_i/F（空乘积为 1）。
- T=Σ_i M_i∏_{j≠i}P_j，故 D=(FT−U ΣB_i)/(FU)。
- W=Σ_i(A_i−A_(i+1))²，故 R=W/L²。
- 因而 H=135L²(FT−U ΣB_i)−16WFU=135L²FU(D−(16/135)R)。H 与所求差值同号。

为了验证 H≥0，把四个 q 由小到大排序为 s_0,…,s_3，设 x_0=s_0、x_k=s_k−s_(k−1)（k=1,2,3）、x_4=1/2−s_3。所有 x 非负且总和 1/2。证书选 L=2Σx，按每个排列将 A_i 写为相应前缀和（所以实际 q 的表示对应 L=1）。再把每个坐标区域一分为二：x_1≥x_3 时令 x_1=y_1+y_3、x_3=y_3；x_3≥x_1 时令 x_3=y_3+y_1、x_1=y_1；其余 x_k=y_k。所有 y 非负。包括并列和相等的边界在内，24×2 个区域覆盖整个允许域。

附带脚本以 BigInt 精确展开每个区域的 H，验证所有非零系数严格为正（未出现的系数为零），并验证 y_1^10、y_2^10、y_3^10 的系数各自严格为正。指数以 16 为底编码，因总次数最多 10，不会产生指数进位。R>0 意味着三个内部间距至少有一个非零，故 y_1、y_2、y_3 至少一个严格为正，从而 H>0。选择 R>0 时等号取不到。

## 匹配上界

取 q=(1/2,1/2,z/2,z/2)，0<z<1，Lean 文件中的见证引理 witness_residual 和 witness_quotient 分别计算 R=(1−z)²/2 与 D/R=16(2−z)/(3(2+z)(16−z²))。令 z 从下方趋近 1，商趋于 16/135；所以全域下确界至多为 16/135。与全域下界合并即得所求。见[FourCycleLocalInfimum.lean](FourCycleLocalInfimum.lean) 中的已核验局部证明及见证。

## 复现与边界

运行：node verify-global.cjs

预期：PASS: 48 charts, 955-960 nonzero monomials per chart, all coefficients nonnegative; strict gap terms verified.

目前全域下界属于可复现的精确代数证书，尚未录入 Lean；没有用浮点采样替代全域验证，也未对外发表或主张文献首创。

## 背景和复现

**English summary.** For the four-site recurrence and domains defined above, the sharp global infimum of D/R is 16/135. No nonconstant configuration attains it. The global lower bound is an exact polynomial certificate, not a Lean-formalized theorem. The Lean file verifies the local infimum and an extremizing family.

模型和平方余项的背景见 [Alternating Chain Stability 公开原稿第 3 节](https://github.com/gamehhh7/alternating-chain-stability/blob/3a7012e285a7482a9caadc5130cc21bbe8057172/paper-zh.md)。本仓库不声称文献首创或同行评审。

要复查 Lean 部分，请使用 Lean 4.36.0 和 [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)。在已准备好依赖与预编译缓存的 Mathlib 项目目录中运行 “lake env lean” 并传入本仓库 FourCycleLocalInfimum.lean 的绝对路径。文件末尾会打印定理的公理依赖；预期主定理仅依赖 propext、Classical.choice、Quot.sound。
## 独立复核

还可运行 “python audit.py”（Python 3，仅需标准库）。该脚本从等价递推独立推导清分母多项式，用五元组记录指数，不使用 JavaScript 的打包方法。两套实现的 45,952 条排序后非零系数记录一致，SHA-256 为 00c7313f949e8861776401d5799016e6368799a9f7e36ccbad8f8be15e7ae770。