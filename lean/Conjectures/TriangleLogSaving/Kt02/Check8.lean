import Conjectures.TriangleLogSaving.Kt02.Groups

/- 本文件依据 Amaori 在哥德巴赫研究台的 KT04 证明修改，原作采用 Apache-2.0。
   原作校验值 5394c9a96cee7b92aa8119e86c703789545c412e83e8fc5b54ef4b7bbaf620f6。
   本题改用三组偶交的构造，重新计算见证及其有限证书，并调整模块及命名空间。 -/

namespace KTTwo
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root24 : ∀ i : Fin 4, goodRoot (24+i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root25 : ∀ i : Fin 24, goodRoot (28+i.val) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 380000000 in
lemma root26 : ∀ i : Fin 36, goodRoot (52+i.val) = true := by decide +kernel

end KTTwo
