-- §2.1　Common の群の記法、定義5・注意6・例7の内積、命題10のユニタリ化。
-- 定義8・注意9は SU2.Basic（命題13から読み込まれる）。
import SL2.SU2.Unitarization

-- §2.1　定義12と命題16。命題13・定理15は下の Cyclic が DoubleCover 経由で読み込む。
import SL2.Quaternion.Basic
import SL2.SU2.Involutions

-- §2.3–2.7　各群が共有する生成行列は Subgroups.Generators にある。
import SL2.Subgroups.Cyclic             -- §2.3
import SL2.Subgroups.BinaryDihedral     -- §2.4
import SL2.Subgroups.BinaryTetrahedral  -- §2.5
import SL2.Subgroups.BinaryOctahedral   -- §2.6
import SL2.Subgroups.BinaryIcosahedral  -- §2.7
