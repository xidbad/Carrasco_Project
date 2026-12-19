# Carrasco 形式化の修正計画

2026-12-14 時点の計画。[原典](text/Carrasco_Project.pdf) 第2章の定理3は [Classification.lean](SL2/Theorem3/Classification.lean) の `theorem_3` で証明済み。被覆 $π : SU(2) → SO(3)$ には `su2ToSO3` を使う。

2026-12-19 に第2章のファイル参照を更新。以下のチェック欄は計画時点のもの。各節の実装済みの定理と読み順は [SL2 の案内](SL2/README.md) を参照。

## 0. §2.2 の構成と実装順（pp. 15–20）

[Involutions.lean](SL2/Section2_1/Involutions.lean) の `consequently` は `odd_unit_cyclic` を使って巡回性を証明済み。[Construction.lean](SL2/Section2_2/Construction.lean) の `construction` に続き、各型の標準部分群への共役を [Classification.lean](SL2/Theorem3/Classification.lean) で構成した。

| 原典 | Lean で示すこと | 計画上の対応 |
|---|---|---|
| Step 1（pp. 15–18） | `prop10` で有限部分群を $H ≤ SU(2)$ に移し、$K=π(H)$ の有限性と位数を得る。 | 下記の座標計算と手順1 |
| Step 2（pp. 18–19） | 球面上の回転軸の端点を軌道に分け、5種類の回転群への共役を示す。 | 手順2 |
| Step 3（p. 20） | 各標準回転群を持ち上げ、行列と四元数による生成元を照合する。 | 手順3から定理3へ |

### Step 1 の座標計算

- [ ] [Coordinates.lean](SL2/Section2_2/Coordinates.lean) で $w=z_1\overline{z_2}$ とおき、原典の変数変換を次の実数値の写像として定義する。
  $$F:\mathbb C^2\to\mathbb R^3,\qquad F(z)=(X,Y,Z)=(|z_1|^2-|z_2|^2,2\operatorname{Re}w,-2\operatorname{Im}w).$$
  $\overline{gz}=\bar g\,\bar z$ を使い、$X^2+Y^2+Z^2=(|z_1|^2+|z_2|^2)^2$ から $F(S^3)⊆S^2$ を示す。
- [ ] `remark9` の第1行を $a=p\alpha,\ b=q\beta$ と書く。$p=|a|,\ q=|b|$ とし、零成分の位相は $1$ と選ぶ。$\gamma^2=\alpha\beta,\ \delta=\alpha/\gamma$ とすれば $\gamma\delta=\alpha,\ \gamma/\delta=\beta$ が同時に成り立つ。$(p,q)=(\cos t,\sin t)$ を使い、$g=\operatorname{diagHom}(\gamma)\,g_2(t)\,\operatorname{diagHom}(\delta)$ を示す。
- [ ] [CircleMaps.lean](SL2/Common/CircleMaps.lean) の `diagHom`、`g2`、`rotX`、`rotZ` を使い、対角因子 $e^{-it}$ と実回転因子がそれぞれ $X$ 軸、$Z$ 軸の倍角回転を誘導することを計算する。`conjMatrix_eq` と比較して基底変換 $P$ を確定し、$F(gz)=P\,π(g)\,P^{-1}F(z)$ を証明する。核の判定には `su2ToSO3_ker` を使う。分類には既存の被覆を直接使えるため、座標計算と手順1は独立に進められる。

## 1. 被覆の逆像（§2.2）

- [ ] [CoverSubgroups.lean](SL2/Section2_2/CoverSubgroups.lean) に `Subgroup.Gbar` と制限準同型の核・位数に関する補題をまとめる。`su2ToSO3.subgroupMap H` の核は `plusminusI.subgroupOf H` である。`consequently` からこの部分を取り出し、巡回性の証明に先立って両方の位数公式を使えるようにする。

- [ ] $-I_2 ∈ H$ なら $H = π^{-1}(π(H))$ となることを示す。
- [ ] 有限部分群 $K ≤ SO(3)$ の逆像の有限性と $|π^{-1}(K)| = 2|K|$ を示す。自明部分群も含める。

## 2. 有限回転群の分類（§2.2）

[OrbitCount.lean](SL2/Section2_2/OrbitCount.lean) と [Polyhedra.lean](SL2/Section2_2/Polyhedra.lean) で、有限部分群 $K ≤ SO(3)$ を扱う。

- [ ] [SphereAction.lean](SL2/Section2_2/SphereAction.lean) で $S^2=\{x∈\mathbb R^3\mid\sum_i x_i^2=1\}$ と作用 $R\cdot x=Rx$ を定義する。点安定化群 $K_x$ に対し $K_x=K_{-x}$、$K_{gx}=gK_xg^{-1}$ を示す。原典の軸の指数は $|K_x|$ に対応する。
- [ ] [OrbitCount.lean](SL2/Section2_2/OrbitCount.lean) で極の集合 $P=\bigcup_{g∈K,\ g≠1}\operatorname{Fix}_{S^2}(g)$ の有限性と $K$ による不変性を示す。対蹠点が別軌道に属する場合も含めて点の軌道を数える。

- [ ] 恒等回転以外の元が単位球面上にちょうど2個の固定点を持つことと、各点の安定化群が巡回群であることを示す。
- [ ] 非自明な $K$ について、恒等元以外の元とその固定点の組を二通りに数える。固定点集合の各軌道の代表の安定化群の位数を $m_i$ として、$∑_i (1-1/m_i) = 2-2/|K|$ を導く。
- [ ] 2軌道の場合は巡回群、3軌道の場合は $(2,2,n)$、$(2,3,3)$、$(2,3,4)$、$(2,3,5)$ に絞る。自明群は別に扱う。
- [ ] 2軌道なら両方の安定化群の位数が $|K|$ に等しいことを示す。3軌道なら $2≤m_1≤m_2≤m_3$ として $\sum_i1/m_i>1$ を解き、上の順に $|K|=2n,12,24,60$ を得る。ここまでを `Involutions.lean` に依存しない形で証明し、下記の命題16の帰結に使う。

### 軌道の数え上げから示す命題16の帰結（p. 15 の括弧内）

- [ ] $SO(3)$ の有限部分群の軌道公式から、巡回群以外の各型は偶数位数なので、奇数位数の有限回転群は巡回群であることを示す。
- [ ] `consequently` の証明中の奇数性と同型 $G ≃ π(G)$ を使い、$-I_2 ∉ G$ なら $G$ が巡回群であることを示す。[Involutions.lean](SL2/Section2_1/Involutions.lean) の `consequently` の証明を完成させる。

### 各型の共役の構成

- [ ] [Polyhedra.lean](SL2/Section2_2/Polyhedra.lean) で標準頂点集合とそれを保つ回転部分群を定義する。軌道の大きさ $|K|/m_i$ から四面体の4点、八面体の6点、二十面体の12点を選び、内積と安定化群の作用から配置を決める。$(2,2,2)$ では互いに直交する3軸を扱う。

- [ ] 各場合に回転軸と軌道から標準的な回転群への共役を構成する。補題4の双対性を使い、立方体と正八面体、正十二面体と正二十面体の回転群をそれぞれ同定する。

## 3. 具体的な群と被覆の対応（§2.3–2.7）

[Generators.lean](SL2/Common/Generators.lean) に複数の群で使う生成行列の補題を置く。二項二面体群と3つの二項多面体群について、SL 内の生成行列が SU に属することを確認し、SU 内の部分群を `su2ToSL` で送ると目的の部分群になることを示す。各群の位数は既存の `binary_*_order` で証明済み。包含写像の単射性で位数を移し、$-I_2$ の所属と手順1の公式から像の位数を求める。標準回転群への包含と位数の一致から等号を得る。

| 対象 | 残る証明 |
|---|---|
| [巡回群](SL2/Section2_3/Cyclic.lean) | $n ≥ 1$ で $π(C_{2n}) = \overline G_n$ と $π^{-1}(\overline G_n) = C_{2n}$ を示す。奇数位数の部分群については、この逆像の中で位数 $n$ の部分群が一意であることを示す。 |
| [二項二面体群](SL2/Section2_4/BinaryDihedral.lean) | $n ≥ 2$ で $A_n,j$ の像が位数 $2n$ の二面体回転群を生成し、その全逆像が $BD_{4n}$ になることを示す。$n=1$ は位数4の巡回群と共役になることを確認する。 |
| [二項四面体群](SL2/Section2_5/BinaryTetrahedral.lean) | $i,j,B$ の像が正四面体の回転群全体を生成することを示し、元の群の位数24から像の位数12を得る。 |
| [二項八面体群](SL2/Section2_6/BinaryOctahedral.lean) | $j,B,C$ の像を正八面体の回転群と同定し、元の群の位数48から像の位数24を得る。 |
| [二項二十面体群](SL2/Section2_7/BinaryIcosahedral.lean) | $j,D,E$ の像を正二十面体の回転群と同定し、元の群の位数120から像の位数60を得る。 |

- [ ] 巡回群では `coverMap_gen` と $(\epsilon_{2n})^2=\epsilon_n$ を使う。奇数 $n$ の `map_Cn_eq_Gbar`、`Cn_mulEquiv_image` と全 $n>0$ の `map_Cn_eq_cyclicSubgroup` を再利用する。
- [ ] 四元数表示（§§2.3.1–2.7.1）では `map_Cn_eq_CnQuat` を手本に、`SU2_equiv_U` による生成元と生成部分群の像を求める。原典と生成元が異なる場合は相互の包含または明示的な共役で比較する。

## 4. 定理3の共役分類（p. 8、§§2.2–2.7）

[定理3](SL2/Theorem3/Classification.lean) はユニタリ化の後、単位四元数のトレースによる同時共役を使って5系列のいずれかに移す。証明の流れは [SL2 の案内](SL2/README.md) を参照。

- [ ] 代表の重複を除くため、位数が一致する場合も巡回性や回転群の像の構造を使って異なる型を区別する。

### Jordan の別証明（§2.8、p. 29）

共役類ごとの数え上げは [Jordan.lean](SL2/Section2_8/Jordan.lean) の `jordan_equation` を参照。

- [ ] $Z=G∩\{\pm I_2\}$ とおく。有限群 $G$ の元 $x∈G\setminus Z$ は異なる二つの固有値を持つ。固有基底で中心化群を対角化し、異なる極大可換部分群の共通部分が $Z$ となることを示す。
- [ ] $G=Z$ を先に処理する。極大可換部分群 $K$ の正規化群が二つの固有直線を置換することから $[N_G(K):K]∈\{1,2\}$ を得る。
- [ ] 共役類代表 $K_i$ ごとに中心の重複を除いて数え、$|G|-|Z|=\sum_i[G:N_G(K_i)](|K_i|-|Z|)$ を導く。この整数条件を解いて手順4の結果と照合する。

## 5. 第3章以降

- [ ] 注意11に沿って平均内積とユニタリ化を一般の有限次元に拡張し、3次で使える形にする。
- [ ] [SL3/Common/Basic.lean](SL3/Common/Basic.lean) に可約性と原始性の定義をそろえ、第3章の各型の生成行列、有限性、分類を順に扱う。
- [ ] §§3.1–3.2（pp. 34–39）では共通不変部分空間と、群が置換する直和分解を定義する。可約な (A), (B) と単項行列で表される (C), (D) の標準形を示す。
- [ ] §§3.3–3.7（pp. 39–53）では原始群を正規部分群の型で分ける。(E)–(L) の位数 $108,216,648,60,168,180,504,1080$ を個別に検証し、§3.6 で追加の型が生じないことを示して §3.7 の分類にまとめる。
- [ ] §4.1（pp. 53–63）では多項式環への群作用と相対・絶対不変式を定義する。巡回群で単項式の不変条件を求め、2次の各群、次に3次の例で生成元と関係式を検証する。
- [ ] §4.2（pp. 63–65）では自然表現とのテンソル積の重複度を辺の本数とする McKay グラフを構成し、定理49の拡大 Dynkin 図との対応を各型で示す。Du Val 特異点の解消との対応は幾何側の定義を整えてから扱う。§4.3 は今後の研究課題として記録する。

各段階で新規モジュールを [SL2.lean](SL2.lean) または [SL3.lean](SL3.lean) から読み込めるようにする。`lake build` と主要定理の `#print axioms` で検証し、完了した項目はこの計画から削除する。
