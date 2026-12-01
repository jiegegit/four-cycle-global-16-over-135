# 四点闭链在可变上界下的全域最优常数

2026 年 12 月 1 日

**定理。** 对每个实数 $0<\rho<1$，四个间距因子独立取值于 $0<q_i\le\rho$。保持原递推、余项和平方差的定义，则

$$
\boxed{\displaystyle C_4(\rho)=\inf_{R(q)>0}\frac{D(q)}{R(q)}
        =\frac{1-\rho}{(1+\rho)^3(1+\rho^2)}.}
$$

每个 $R>0$ 的构形都给出严格大于右端的商。该值由相邻两点固定在 $\rho$、另外两点一起从下方趋于 $\rho$ 的构形逼近。代入 $\rho=1/2$ 得 $16/135$。两套整数证书覆盖整个开参数区间，Lean 检验了见证、极限和下确界的上界。[12 区域证书](verify-lower.cjs) · [独立的两区域证书](independent-check.cjs) · [见证的 Lean 证明](Witness.lean)

## 定义与基线

下标按模四计算。令 $p_i+q_i p_{i+1}=1-q_i$、$t_i=(1-q_i)/(1+q_i)$，并令

$$
D=\sum_{i=0}^3(t_i-p_i),\qquad R=\sum_{i=0}^3(q_i-q_{i+1})^2 .
$$

四元线性方程组的系数矩阵只有主对角和循环移位两项对行列式有贡献，故其行列式为 $1-\prod_iq_i>0$，解存在且唯一。$R=0$ 当且仅当四点全等，此时常向量 $p_i=t_i$ 满足递推，故 $D=0$。其余构形中，坐标可以并列，也可以有多个坐标取上端点。

原递推、$t_i$ 和平方恒等式 $D=\tfrac14\sum_i t_i(p_i-p_{i+1})^2$ 见固定版本手稿第 3 节。本文在其四点特例中，以相邻 $q$ 差的平方和作分母，允许四个因子独立变化。[原手稿，第 3 节](https://github.com/gamehhh7/alternating-chain-stability/blob/3a7012e285a7482a9caadc5130cc21bbe8057172/paper-zh.md)

## 用精确见证确定候选值

取 $q=(r,r,s,s)$，其中 $0<s<r=\rho<1$。记 $\delta_i=t_i-p_i$ 和 $\Delta=t(s)-t(r)=2(r-s)/[(1+r)(1+s)]$，其中 $t(x)=(1-x)/(1+x)$。由原递推有 $\delta_i+q_i\delta_{i+1}=q_i(t_{i+1}-t_i)$。四式依次给出 $\delta_0=-r\delta_1$、$\delta_2=-s\delta_3$ 以及

$$
\delta_1-rs\delta_3=r\Delta,\qquad \delta_3-rs\delta_1=-s\Delta .
$$

解此二元方程，代入 $D=(1-r)\delta_1+(1-s)\delta_3$，得 $D=(1-r)(1-s)(r-s)\Delta/(1-r^2s^2)$。因此

$$
R=2(r-s)^2,\qquad
\frac{D}{R}=\frac{(1-r)(1-s)}{(1+r)(1+s)(1-r^2s^2)}.
$$

化简后的分母在 $s=r$ 仍为正。令 $s\uparrow r$，用 $1-r^4=(1-r)(1+r)(1+r^2)$，得到极限

$$
f(r)=\frac{1-r}{(1+r)^3(1+r^2)} .
$$

因此 $C_4(\rho)\le f(\rho)$。取极限时所有被取商的构形均满足 $R>0$。Lean 定理 `FourRho.attainable` 给出带量词的结论。任取 $\eta,\varepsilon>0$，都存在 $0<r-s<\eta$ 的合法构形，其商与 $f(r)$ 相差小于 $\varepsilon$。在 $r=1/2$、$s=z/2$、$0<z<1$ 时，精确商化为 $16(2-z)/[3(2+z)(16-z^2)]$，与固定上界的见证一致。[见证、商与单侧极限](Witness.lean)

## 全域下界

令 $\mu=\max_i q_i$。在 $(0,1)$ 上，$f$ 的正分子严格递减、正分母严格递增，所以 $f(\mu)\ge f(\rho)$。下证更强的结论 $D>f(\mu)R$（$R>0$）。

### 清正分母

任选实数 $L>0$，令 $A_i=Lq_i$、$M=L\mu=\max_i A_i<L$。记

$$
\begin{gathered}
P_i=L+A_i,\quad E_i=L-A_i,\quad F=L^4-\prod_i A_i,\quad U=\prod_iP_i,\\
B_i=L^3 E_i-L^2A_iE_{i+1}+L A_iA_{i+1}E_{i+2}
        -A_iA_{i+1}A_{i+2}E_{i+3},\\
T=\sum_i E_i\prod_{j\ne i}P_j,\qquad W=\sum_i(A_i-A_{i+1})^2,\qquad
V=(L+M)^3(L^2+M^2).
\end{gathered}
$$

四条递推给出 $Fp_i=B_i$，逐项通分得 $D=(FT-U\sum_iB_i)/(FU)$，且 $R=W/L^2$。用 $f(M/L)=(L-M)L^4/V$，可得如下 13 次齐次多项式

$$
H=V(FT-U\textstyle\sum_i B_i)-(L-M)L^2 WFU
  =VFU\,[D-f(\mu)R].
$$

$V,F,U$ 都严格为正。Lean 定理 `FourRhoBridge.certificate_pos_iff` 从原递推和定义验证了 $H>0$ 与 $f(\mu)<D/R$ 的等价关系。下面两套整数计算分别证明 $R>0$ 时 $H>0$。[恒等式与符号的 Lean 证明](Bridge.lean)

### 循环排序与 AM–GM 证书

将 $(q_i)$ 排为 $s_0\le s_1\le s_2\le s_3$，记 $x_0=s_0$、$x_j=s_j-s_{j-1}\ (1\le j\le3)$、$x_4=1-s_3$。取 $L=\sum x_j=1$，令各 $A_i$ 为对应秩的前缀和，即恢复原实数构形。计算中保留形式变量 $L=\sum x_j$，可得齐次多项式。循环移位保持原递推与 $D,R$，故可将一个最小坐标移至首位，余下三个秩有六种顺序。并列时任选一种适合的排序。每个顺序再按 $x_1\ge x_3$ 与 $x_3\ge x_1$ 分为两个区域，二者包含共同边界。若 $x_j\ge x_k$，置 $x_j=y_j+y_k,\ x_k=y_k$，其他变量原样。所得 12 个区域覆盖所有构形，$y_i\ge0$，$y_4>0$。

在十个区域上，$H$ 展开后所有非零系数均为正。秩序 $0132$ 和 $0231$ 在 $x_3\ge x_1$ 时各有 16 个负系数。证书在这两个区域逐组取出三项

$$
a\,y^u-n\,y^k+b\,y^v,\qquad u+v=2k,\qquad 4ab\ge n^2,\qquad a,b,n>0 .
$$

由于 $y^{u}y^{v}=(y^{k})^2$，AM–GM 给出这三项之和非负，包括某些 $y_j=0$ 的情形。脚本从表中取 $k,u,a$，以剩余负系数的绝对值为 $n$，取 $b=\lceil n^2/(4a)\rceil$。它逐坐标核对 $v=2k-u$，从当前余额中各扣除 $a,b$，并消去对应负项。最后检查余式的所有非零系数均为正。指数以 16 为底打包，所有中间乘积总次数至多 13，故指数相加无进位。每个区域都保留 $y_j^3y_4^{10}\ (j=1,2,3)$ 的正系数。$R>0$ 保证 $y_1,y_2,y_3$ 至少有一个为正，又有 $y_4=1-\mu>0$，故 $H>0$。[配额表与检查器](verify-lower.cjs)

### 最不利循环顺序的独立证书

写 $z_i=(1+p_i)/2$、$F_0=1-\prod_iq_i$、$S=\sum_iq_iq_{i+1}$，并以 $e_3$ 表示四个 $q$ 的三次基本对称多项式。原递推变为 $z_i=1-q_i z_{i+1}$。四次代回得到 $F_0 z_i=1-q_i+q_iq_{i+1}-q_iq_{i+1}q_{i+2}$，故

$$
\sum_i z_i=\frac{4-\sum_iq_i+S-e_3}{F_0},\quad
D=2\left(\sum_i\frac1{1+q_i}-\sum_i z_i\right),\quad
R=2\sum_i q_i^2-2S .
$$

在固定多重集上，$D-f(\mu)R$ 中依赖循环顺序的部分只有 $-2(1/F_0-f(\mu))S$。因 $0<F_0<1$ 且 $0<f(\mu)<1$，系数严格为负。将四数排序为 $a\le b\le c\le d$。四边形的对顶配对只有三种，对应的 $S$ 分别为 $(a+d)(b+c)$、$(a+c)(b+d)$、$(a+b)(c+d)$。第一式减后两式分别是 $(b-a)(d-c)$ 与 $(c-a)(d-b)$，都非负。循环顺序 $(a,b,d,c)$ 实现第一式，故在同一多重集上使 $D-f(\mu)R$ 最小。并列时允许多个顺序同时实现最小值。

取 $L=1/(1-\mu)$，则 $L-M=1$。以下以 $a>0$ 表示缩放后的最小坐标，$v$ 表示中间间距。若下方间距大于等于上方，三个间距写成 $(u+w,v,w)$。若上方大于等于下方，则写成 $(u,v,u+w)$。两处都有 $u,v,w\ge0$。脚本从上述 $z$ 的公式重新建立清分母式。在第一个区域，$H$ 本身有 2241 个正系数。在第二个区域，乘以 $[aw+(u+v)^2]^4$ 后，有 9034 个正系数。乘子在 $R>0$ 时严格为正，因为 $u+v>0$ 或者 $w>0$ 且 $a>0$。两个展开式均无负系数。首区域含 $2au^2,4v^3,16w^3$，次区域含 $16u^{11},4v^{11},2a^5w^6$。若三个间距未全消失，这些项中至少有一个严格为正。

这里可用一次大整数代入精确读出全部系数。$H$ 的总次数至多 13，乘子增加至多 8 次。故用 $k=e_0+22e_1+22^2e_2+22^3e_3$ 编码每个指数向量时不会混叠。将变量依次代成 $B,B^{22},B^{22^2},B^{22^3}$，其中 $B=2^{80}$。为控制进位，另将同一表达式的每个减号改为加号，令四个变量全为 1。由系数绝对值之和对加法的三角不等式及对乘法的次乘性，所得数分别给出两区域的上界 $15\,553\,364\,779\,656$ 和 $7\,193\,477\,424\,375\,000$，均小于 $B/2$。于是每个真系数都是对应余数在 $(-B/2,B/2)$ 中的唯一代表，每步读出该系数，从当前整数减去它再除以 $B$，即可逐位恢复全部有符号系数。[排序与平衡进位检查器](independent-check.cjs)

## 锐性、核验范围与适用边界

合并严格下界与单侧逼近即得定理。由公式还可读出 $C_4(\rho)\to1$（$\rho\downarrow0$），且 $C_4(\rho)/(1-\rho)\to1/16$（$\rho\uparrow1$）。这些是开区间内的参数极限。若允许 $\rho=1$，全一构形处的递推会失去唯一性，须另行定义端点问题。

Lean 4.36.0 与 Mathlib v4.36.0 核验了原递推到 $H$ 的恒等式、正性等价、见证的精确商、单侧极限与下确界上界。`FourRho.infimum_eq_of_lower` 明确以全域下界为假设。实数区域覆盖、排序和正项严格性的论证见上文，所用多项式系数与配额由两套 Node 整数程序核验。本定理的锐性针对四个独立因子和所定义的 $R$。文献优先权、其他周期及固定总间距下的锐性均超出本文范围。[Lean 恒等式](Bridge.lean) · [Lean 锐性与条件下确界](Witness.lean)

## 原始文献与半参数基线

- OpenAI Codex 的研究手稿《交替粒子链的等距结晶分界与高斯链的长波失稳》第 3 节给出本文采用的递推和平方余项。按该手稿的每粒子归一化，四点时 $D/4$ 是超出逐间距下界的余量。计算相对等距链的总能量差还要加上一个来自双曲正切凹性的余项。[固定版本手稿](https://github.com/gamehhh7/alternating-chain-stability/blob/3a7012e285a7482a9caadc5130cc21bbe8057172/paper-zh.md)
- 当 $\rho=1/2$ 时，本定理给出全域下确界 $16/135$，并保留固定上界见证的完整商公式。此前的四点结果分别给出了趋近上端点的局部 Lean 定理和覆盖整个半参数域的整数证书。[固定版本的半参数证明与源码](https://github.com/jiegegit/four-cycle-global-16-over-135/blob/53857514870bdb6e40c827c78d73b0de7501e105/README.md)
- 关于粒子模型，Bétermin、Knüpfer 和 Nolte 的 *Note on Crystallization for Alternating Particle Chains* 讨论固定密度的交替粒子链。其猜想 2.7 涉及 $f(r)=F(r^2)$、$F$ 完全单调时的等距最优性。本文中的 $\rho$ 是单个因子 $q_i$ 的上界，四个间距之和可变。[期刊原文](https://doi.org/10.1007/s10955-020-02603-2)
- 关于逐间距估计，Buttà、Esposito、Giuliani 和 Marra 在 *Froth-like Minimizers of a Non-Local Free Energy Functional with Competing Interactions* 的式 (2.4)–(2.6) 列出交替自旋块的能量下界及含双曲正切的等块能量。该文将式 (2.4) 归引于 Giuliani、Lebowitz 和 Lieb 的早期工作。Codex 的研究手稿 *A Gaussian counterexample and a Riesz bound for alternating particle chains* 解释了自旋块估计与粒子链指数核逐间距估计之间的联系。[自旋块论文公式](https://arxiv.org/html/1206.3846v1#S2.E4) · [早期论文](https://doi.org/10.1103/PhysRevB.80.134420) · [英文手稿固定版本](https://github.com/xiujiang4/alternating-particle-chains/blob/4c92f3aea0bd43931001f12f660b43e5d3ccb628/en/paper.tex#L64-L94)
