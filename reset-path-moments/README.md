# Finite-path random walks with stochastic resetting

[中文报告与证明](报告.md) · [六步研究记录](六步记录.html)

本课题研究双吸收端有限路径中，固定起点、改变重置点时，先到右端的概率和成功者所需的步数。每次重置计一步。

- 五点路径：从 3 出发，以先到 4 为成功。对任意严格介于 0 和 1 的重置概率，重置到 1、3、2 的成功者平均步数依次严格递增，但重置到 1 的成功概率最低。
- 高频重置：在左半区重置时，直达比例的临界位置是 i=2r，条件第 k 阶时间矩另有临界位置 i=(k+2)r。即使成功者几乎都沿最短路到达，极少数长轨迹仍可能让平均用时发散。
- 这是对既有重置模型的显式排序与渐近分析，不主张发表优先权。直接先例及模型差异见报告末节。

## 复现

```sh
python -B -u check_exact.py
```

Python 3.10+，只需标准库。检查 N=2 至 9、所有内部起点与重置点、0 至 3 阶的 816 项联合矩首项。它是精确有限范围检查，不是一般定理的证明。

Lean 使用 4.36.0、Mathlib v4.36.0（`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。若已有该版本 Mathlib 项目及编译缓存，从 Mathlib 根目录执行 `lake env lean /完整路径/ResetPath.lean`（请替换为文件的实际绝对路径）。附带的 Windows 脚本适用于如下并列目录结构：本课题目录、`lean-verification/mathlib4` 与 `lean-verification/lean-4.36.0-windows`；需有已就绪的 Mathlib 缓存和 Git。

```powershell
pwsh -NoProfile -File ./verify-lean.ps1
```

Lean 验证第一步方程给定后的唯一性、显式解、五点排序及一个特例的极限；概率模型到方程的推导、任意路径和固定阶数的渐近证明见[报告](报告.md)。[Lean 输出](lean.log)、[Python 输出](exact.log)中的本机绝对路径已去除。
