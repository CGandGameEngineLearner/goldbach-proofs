# `ψ₂` 一階／二階差分工具模組（2026-12-02）

本目錄記錄三個新的**工具模組**，把「無條件的 `ψ₂` 顯式公式」接到「`ψ` 的顯式界」上。它們只依賴
倉庫已入庫的模組和 Mathlib，在鎖定工具鏈 Lean `v4.36.0`、Mathlib `fc4f59e5` 下通過 `lake build`，
`#print axioms` 只出現 `[propext, Classical.choice, Quot.sound]`，並已通過
`python tools/check_goldbach_tool.py` 的平台靜態守衛。模組名符合平台對社區模組的格式要求
（`Conjectures.<課題>.<引理>`），主定理名與模組名一致（`verify_tool.py` 的
`#print axioms <模組>`／`#check @<模組>` 探針依此解析），其他用戶在自己的證明文件頂部單獨寫一行
`import <模組名>` 即可使用。

| 模組 | 主定理 | 社區依賴（直接 + 間接） |
| --- | --- | --- |
| `Conjectures.Goldbach.PsiFromPsiInt` | 帳篷核恆等式、`Δ²ψ₂` 作為 Fejér 平滑 `Λ` 和、核質量 `h²` | 0（僅 Mathlib） |
| `Conjectures.Goldbach.PsiDeSmooth` | 一階差分反演：`(ψ₂ x − ψ₂(x−h))/h ≤ ψ x ≤ (ψ₂(x+h) − ψ₂ x)/h` | `PsiFromPsiInt`（1 個） |
| `Conjectures.Goldbach.PsiFromExplicitFormula` | 顯式公式 ⇒ `ψ` 的顯式上界，以及該鏈的 `4√x` 壁壘 | 4 個 |

三個模組的社區依賴閉包都遠小於平台上限 16，且都不含 `sorry`／`axiom`／`set_option`。

## 0. 兩個差分不是同一回事（本筆記的核心更正）

`ψ₂ x = ∑_{n ≤ x} (x − n) Λ(n)` 是 `ψ` 的**一階**積分（`ψ₂ x = ∫₀^x ψ`）。因此：

- **一階差分／除以 `h`**（去平滑）給出 `ψ` 的單側界，主項貢獻
  `((x+h)² − x²)/2 = xh + h²/2`，於是 `ψ x ≤ x + h/2 + ‖zeroDiff‖/h + 2E/h`。
  這才是「`ψ` 的界」那條鏈，去平滑代價是 `h/2`（不是 `h log²x`）。
- **二階差分／除以 `h²`** 給出的是 `Λ` 測度的**局部平滑密度**，不是 `ψ` 的平均：
  `Δ²ψ₂ x = ∑ n ∈ Icc 1 ⌊x+h⌋₊, max (h − |x−n|) 0 · Λ n`。
  由顯式公式，`x^{ρ+1}/(ρ(ρ+1))` 的二階差分約為 `h² x^{ρ−1}`，故歸一化後是
  `1 − ∑_ρ x^{ρ−1}/ρ = ψ x / x`（低階項除外），量級是 `ψ x / x ≈ 1`。三點誤差 `E` 傳播為
  `4E/h²`，要從它得到 `ψ x` 還要再乘 `x`，比去平滑差得多。

所以二階差分模組是一條**精確恆等式**（可供密度層級命題使用），**不是** `ψ` 界鏈的一步。舊稿把它
寫成「把 `ψ₂` 的界變成 `ψ` 的加權平均界」「這是 `0.94√x` 解析組裝的輸入」，那是錯的，本版已更正。

## 1. `PsiFromPsiInt`：二階差分＝Fejér 平滑的 `Λ` 和

- `psiInt`：`ψ₂` 的定義，與 `GoldbachRealPsi.first_premise`、
  `ZetaTruncatedExplicitPsi` 中的表達式逐字一致；
- `tent_second_diff`：`max (a+h) 0 − 2 max a 0 + max (a−h) 0 = max (h − |a|) 0`（四段分支）；
- `psiInt_eq_sum_tent`：`ψ₂` 可用任意 `N ≥ ⌊x⌋₊` 求值（多餘項因 `x − n < 0` 消失）；
- `psiInt_secondDiff`：`Δ²ψ₂ x = ∑ n ∈ Icc 1 ⌊x+h⌋₊, max (h − |x−n|) 0 · Λ n`；
- `mainTerm_secondDiff`：核的總質量 `(x+h)²/2 − 2(x²/2) + (x−h)²/2 = h²`；
- `psiInt_secondDiff_div`、`tent_nonneg`、`tent_le`；
- `psiInt_bound_of_secondDiff`（實）與 `psiInt_bound_of_secondDiff_complex`（複）：若
  `|ψ₂ t − f t| ≤ E` 在 `x−h, x, x+h` 三點成立，則核心加權和與 `Δ²f` 相差不超過 `4E`；
- `Conjectures.Goldbach.PsiFromPsiInt`：模組主定理，把上述三條打包。

複用價值：任何需要「`ψ₂` 與 `Λ` 局部密度」精確換算的命題（密度層級、平滑計數）都可直接用；模組只
依賴 Mathlib，導入成本最低。

## 2. `PsiDeSmooth`：一階差分反演（真正通住 `ψ` 的一步）

關鍵觀察：`ψ₂` 的一階差分用**截斷斜坡核** `min h (max t 0)`（`ramp_diff`），不是帳篷核。這讓 `ψ`
的上下界直接可得，且去平滑代價只有 `h/2`。

- `ramp_diff`：`max a 0 − max (a−h) 0 = min h (max a 0)`（`h ≥ 0`）；
- `psi_eq_sum_Icc_one`：`ψ x = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n`（與 `psiInt` 的指標一致，便於對接）；
- `psiInt_diff_eq`：`ψ₂ x − ψ₂(x−h) = ∑ n ∈ Icc 1 ⌊x⌋₊, min h (max (x−n) 0) · Λ n`；
- `psiInt_sub_diff_le`／`psiInt_sub_div_le`：下側反演 `(ψ₂ x − ψ₂(x−h))/h ≤ ψ x`；
- `mul_psi_le_psiInt_add_diff`／`psi_le_psiInt_add_div`：上側反演 `ψ x ≤ (ψ₂(x+h) − ψ₂ x)/h`；
- `psi_le_of_approx`：接口——`ψ₂` 的近似 `f` 帶誤差 `E`，則 `ψ x ≤ (f(x+h) − f x + 2E)/h`；
- `Conjectures.Goldbach.PsiDeSmooth`：模組主定理，兩個單側反演。

## 3. `PsiFromExplicitFormula`：顯式公式 ⇒ `ψ` 的界（與該鏈的壁壘）

- `zeroTerm`、`fExp`、`fExpRe`、`zeroDiff`、`explErr`：零點項、近似函數（與倉庫顯式公式逐字對齊，
  由 `simpa` 強制驗證）、零差與誤差項；
- `explErr_mono`：`explErr t T` 在 `t ≥ 0`、`T ≥ 3` 時對 `t` 單調；
- `fExp_secondDiff`、`fExp_diff`、`fExpRe_diff_le`：主項精確給出 `h²`，零和按項微分；
- `smoothed_psi_bound`：**共享零集技巧**。顯式公式對每個採樣點只給「存在一個 `Z`」，但倉庫命題用
  **雙條件**刻畫 `Z`，故三點取得的 `Z` 由 `Finset.ext` 直接相等，**無需零點集的共軛對稱性**；
  它走的是二階差分組合，產出的是 Fejér 平滑 `Λ` 和（密度層級）；
- `fejer_psi_bound`：上者的歸一化形式（除以核質量 `h²`），量級 `ψ x / x`，**不是** `ψ` 的界；
- `psi_upper_bound`：**主接口**，走一階差分
  `ψ x ≤ x + h/2 + ‖zeroDiff Z x h‖/h + 2·explErr(x+h) T/h`；
- `psi_sub_le_split`、`psi_sub_le_optimal`：取 `h = 4√x`、`T = x²` 的具體界
  `ψ x − x ≤ 4√x + 8 + (x+4√x)²(2 log x + 5)/(x²√x) + ‖zeroDiff Z x (4√x)‖/(4√x)`；
- `deSmooth_barrier`、`barrier`、`no_094_of_barrier`：這條鏈的 `4√x` 壁壘（見下）；
- `Conjectures.Goldbach.PsiFromExplicitFormula`：模組主定理，`psi_upper_bound` 與 `barrier`。

### 3.1 `4√x` 壁壘：範圍要說清楚

`explErr t T = 2t²(log T + 5)/T + 4t`，其中 `4t` 來自 `first_premise` 的尾項，**不隨 `T` 衰減**；
去平滑除以 `h` 後變成 `8x/h`。而 `h/2 + 8x/h − 4√x = (h − 4√x)²/(2h) ≥ 0`，故

```
3 ≤ T, 0 < h, 0 < x  ⇒  x + 4√x ≤ x + h/2 + 2·explErr(x+h) T/h      （barrier）
0.94√x < h/2 + 2·explErr(x+h) T/h                                    （no_094_of_barrier）
```

正確的解讀是：**在「以 `ZetaTruncatedExplicitPsi` 的現成誤差界為輸入 + 三角不等式傳播 + 一階差分
去平滑」這條具體鏈上**，無論怎麼選 `h, T`、無論零和界多好，右端都不會低於 `x + 4√x`（因為零和項
`‖zeroDiff‖/h ≥ 0`）。這裡 `4x` 是誤差**上界**，不是實際誤差的下界，所以：

- 它**不**排除對同一顯式公式做更精細的、帶符號（可抵消）的餘項估計；
- 它也**不**證明「必須換用 ψ 層截斷公式」是唯一出路。

比較誠實的表述是：要達到 `0.94√x`，這條鏈不夠用；若要沿用積分型公式，需要比 `2t²(logT+5)/T + 4t`
更強的餘項控制；而自然的下一個候選是 ψ 層截斷顯式公式（誤差 `O(x log²x/T) + O(log x)`，無 `O(x)`
項），其缺件「截斷 Perron」在 Mathlib 與本倉庫都還不存在。這個結論對選題仍然有價值：避免在
「現成誤差界 + 去平滑」這條組合上重複投入。

## 4. 本地複現

```sh
cd lean
lake build Conjectures.Goldbach.PsiFromPsiInt
lake build Conjectures.Goldbach.PsiDeSmooth
lake build Conjectures.Goldbach.PsiFromExplicitFormula

cd ..
python tools/check_goldbach_tool.py Conjectures.Goldbach.PsiFromPsiInt \
    Conjectures.Goldbach.PsiDeSmooth Conjectures.Goldbach.PsiFromExplicitFormula
python .agents/skills/goldbach-lean-tools/scripts/verify_tool.py \
    Conjectures.Goldbach.PsiFromExplicitFormula --smoke
```

`tools/check_goldbach_tool.py` 用與 `tools/goldbach.py` 相同的靜態守衛檢查文件（禁用記號、import
頭、定理數量、2 MiB 上限），並打印社區依賴閉包及其大小。`verify_tool.py` 額外跑 `lake build`、
`#print axioms <模組>` 與 import 冒煙文件——三個模組都提供與模組同名的主定理，這兩個探針才解析得到。

## 5. 狀態

三個文件都在本地鎖定工具鏈下 `lake build` 通過，`#print axioms` 為
`[propext, Classical.choice, Quot.sound]`，已通過靜態守衛。它們**尚未進入線上受信模組索引**
（`verified-imports.json`）：要讓其他用戶在線上調用，需要按平台流程把模組合併到 `main` 並登記為
已核驗模組。它們不改動任何凍結命題，也不佔用新的計分任務 ID。

參考來源：`ZetaTruncatedExplicitPsi.lean` 頭部註明的 Sutherland／Prime Number Theorem And／Kebekus／
Cipollina 適配工作；de-smoothing 的標準形狀見 H. L. Montgomery & R. C. Vaughan,
*Multiplicative Number Theory I*, §5；`0.94√x` 的目標值見 J. Büthe, *An analytic method for bounding
ψ(x)*, Math. Comp. **87** (2018), 1991–2009。

---

## English

Three importable tool modules around the unconditional explicit formula for `ψ₂` (Lean `v4.36.0`,
Mathlib `fc4f59e5`, axioms `[propext, Classical.choice, Quot.sound]`). Each module declares a main
theorem whose fully qualified name equals the module name, as the platform conventions and
`verify_tool.py` (`#print axioms <module>`, `#check @<module>`) require.

1. **`PsiFromPsiInt`** — `psiInt` for `ψ₂ x = ∑_{n ≤ x} (x - n) Λ n` (the **first** integral of `ψ`),
   the scalar kernel identity `tent_second_diff`, the exact second-difference identity
   `psiInt_secondDiff`, the kernel mass `mainTerm_secondDiff` (`= h²`), and the three-point bridge
   `psiInt_bound_of_secondDiff` / `..._complex`. The second difference is the Fejér-smoothed
   `Λ`-sum: a local density of the prime measure, **not** an average of `ψ`. Normalised by `h²` it
   has size `ψ x / x`, a three-point error `E` propagates to `4E/h²`, and recovering `ψ` from it
   would cost another factor `x`. The module is an exact identity for density-level statements; it
   is not a step of the `ψ` bound.
2. **`PsiDeSmooth`** — de-smoothing via the **first** difference: `ramp_diff` gives the truncated
   ramp `min h (max t 0)`, hence `psiInt_diff_eq` and the two one-sided inversions
   `(ψ₂ x - ψ₂(x-h))/h ≤ ψ x ≤ (ψ₂(x+h) - ψ₂ x)/h`. The de-smoothing cost is `h/2`, and the error
   enters as `2E/h`; this is the chain that bounds `ψ`.
3. **`PsiFromExplicitFormula`** — feeds `ZetaTruncatedExplicitPsi` into both differences:
   `smoothed_psi_bound`/`fejer_psi_bound` (one zero set shared by `x-h, x, x+h`, obtained from the
   biconditional characterisation without any conjugation symmetry; density-level), and
   `psi_upper_bound` (`ψ x ≤ x + h/2 + ‖zeroDiff‖/h + 2·explErr/h`) with the concrete `h = 4√x`,
   `T = x²` case.

The `4√x` barrier (`deSmooth_barrier`, `barrier`, `no_094_of_barrier`) is scoped to the
de-smoothing chain with the error term `explErr` as given: the `+4x` tail does not decay in `T`,
re-enters as `8x/h`, and the zero-sum term is nonnegative, so this right-hand side never drops
below `x + 4√x`. Because `4x` is an **upper** bound for the error, this does not rule out a sharper
or sign-sensitive treatment of the same remainder, nor does it prove that a `ψ`-level truncated
formula is the only alternative. It does show that this combination cannot reach `0.94√x`; the
natural next candidate is a `ψ`-level truncated formula, whose missing ingredient (truncated
Perron) exists neither in Mathlib nor in this repository.
