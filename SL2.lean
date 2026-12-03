-- §2.1　共通記法、エルミート内積、SU(2)
import SL2.Common
import SL2.SU2.Unitarization  -- 定義5–例7、命題10の平均内積
import SL2.SU2.Basic          -- 定義8・注意9

-- §2.1　四元数から二重被覆へ
import SL2.Quaternion.Basic      -- 定義12
import SL2.SU2.Quaternions       -- 命題13
import SL2.Quaternion.Rotations  -- 定義14・定理15の共役作用
import SL2.SU2.DoubleCover       -- 定理15
import SL2.SU2.Involutions       -- 命題16

-- §2.3–2.7　共通の生成行列と5種類の有限部分群
import SL2.Subgroups.Generators
import SL2.Subgroups.Cyclic             -- §2.3
import SL2.Subgroups.BinaryDihedral     -- §2.4
import SL2.Subgroups.BinaryTetrahedral  -- §2.5
import SL2.Subgroups.BinaryOctahedral   -- §2.6
import SL2.Subgroups.BinaryIcosahedral  -- §2.7
