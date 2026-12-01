import Power10Common
import WideSource20_L0_0
import WideSource20_L0_1
import WideSource20_L0_10
import WideSource20_L0_11
import WideSource20_L0_12
import WideSource20_L0_2
import WideSource20_L0_3
import WideSource20_L0_4
import WideSource20_L0_5
import WideSource20_L0_6
import WideSource20_L0_7
import WideSource20_L0_8
import WideSource20_L0_9
import WideSource20_L1_0
import WideSource20_L1_1
import WideSource20_L1_2
import WideSource20_L1_3
import WideSource20_L1_4
import WideSource20_L1_5
namespace SmallGoldbach.WideSource20
open PrimeCoverage
set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem certifiedSource : PrimeBitmap 3 bits := by
  have eqn : (((((Power10.bits ||| (b265344 ||| b281728)) ||| (b298112 ||| (b314496 ||| b330880))) ||| ((b347264 ||| (b363648 ||| b380032)) ||| (b396416 ||| (b412800 ||| b429184)))) ||| (((b445568 ||| (b461952 ||| b478336)) ||| (b494720 ||| (b511104 ||| b527488))) ||| ((b543872 ||| (b560256 ||| b576640)) ||| (b593024 ||| (b609408 ||| b625792))))) ||| ((((b642176 ||| (b658560 ||| b674944)) ||| (b691328 ||| (b707712 ||| b724096))) ||| ((b740480 ||| (b756864 ||| b773248)) ||| (b789632 ||| (b806016 ||| b822400)))) ||| (((b838784 ||| (b855168 ||| b871552)) ||| (b887936 ||| (b904320 ||| b920704))) ||| ((b937088 ||| (b953472 ||| b969856)) ||| ((b986240 ||| b1002624) ||| (b1019008 ||| b1035392))))))=bits := by decide +kernel
  exact eqn ▸ (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union Power10.certifiedSource (PrimeBitmap.union h265344 h281728)) (PrimeBitmap.union h298112 (PrimeBitmap.union h314496 h330880))) (PrimeBitmap.union (PrimeBitmap.union h347264 (PrimeBitmap.union h363648 h380032)) (PrimeBitmap.union h396416 (PrimeBitmap.union h412800 h429184)))) (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union h445568 (PrimeBitmap.union h461952 h478336)) (PrimeBitmap.union h494720 (PrimeBitmap.union h511104 h527488))) (PrimeBitmap.union (PrimeBitmap.union h543872 (PrimeBitmap.union h560256 h576640)) (PrimeBitmap.union h593024 (PrimeBitmap.union h609408 h625792))))) (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union h642176 (PrimeBitmap.union h658560 h674944)) (PrimeBitmap.union h691328 (PrimeBitmap.union h707712 h724096))) (PrimeBitmap.union (PrimeBitmap.union h740480 (PrimeBitmap.union h756864 h773248)) (PrimeBitmap.union h789632 (PrimeBitmap.union h806016 h822400)))) (PrimeBitmap.union (PrimeBitmap.union (PrimeBitmap.union h838784 (PrimeBitmap.union h855168 h871552)) (PrimeBitmap.union h887936 (PrimeBitmap.union h904320 h920704))) (PrimeBitmap.union (PrimeBitmap.union h937088 (PrimeBitmap.union h953472 h969856)) (PrimeBitmap.union (PrimeBitmap.union h986240 h1002624) (PrimeBitmap.union h1019008 h1035392))))))
end SmallGoldbach.WideSource20
