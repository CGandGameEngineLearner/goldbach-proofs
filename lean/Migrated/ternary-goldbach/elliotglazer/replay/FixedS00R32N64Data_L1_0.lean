import ScaledLiteral
import FixedS00R32N64Data_L0_0
import FixedS00R32N64Data_L0_1
import FixedS00R32N64Data_L0_2
import FixedS00R32N64Data_L0_3
import FixedS00R32N64Data_L0_4
import FixedS00R32N64Data_L0_5
import FixedS00R32N64Data_L0_6
import FixedS00R32N64Data_L0_7
import FixedS00R32N64Data_L0_8
import FixedS00R32N64Data_L0_9
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def expTable : Table Entry := (.branch 480 (.branch 192 (.branch 96 (.leaf expTableP0) (.leaf expTableP96)) (.branch 96 (.leaf expTableP192) (.branch 96 (.leaf expTableP288) (.leaf expTableP384)))) (.branch 192 (.branch 96 (.leaf expTableP480) (.leaf expTableP576)) (.branch 96 (.leaf expTableP672) (.branch 96 (.leaf expTableP768) (.leaf expTableP864)))))
def atanTable : Table Entry := (.branch 96 (.leaf atanTableP0) (.leaf atanTableP96))
def pool : Table Node := (.branch 3264 (.branch 1632 (.branch 768 (.branch 384 (.branch 192 (.branch 96 (.leaf poolP0) (.leaf poolP96)) (.branch 96 (.leaf poolP192) (.leaf poolP288))) (.branch 192 (.branch 96 (.leaf poolP384) (.leaf poolP480)) (.branch 96 (.leaf poolP576) (.leaf poolP672)))) (.branch 384 (.branch 192 (.branch 96 (.leaf poolP768) (.leaf poolP864)) (.branch 96 (.leaf poolP960) (.leaf poolP1056))) (.branch 192 (.branch 96 (.leaf poolP1152) (.leaf poolP1248)) (.branch 96 (.leaf poolP1344) (.branch 96 (.leaf poolP1440) (.leaf poolP1536)))))) (.branch 768 (.branch 384 (.branch 192 (.branch 96 (.leaf poolP1632) (.leaf poolP1728)) (.branch 96 (.leaf poolP1824) (.leaf poolP1920))) (.branch 192 (.branch 96 (.leaf poolP2016) (.leaf poolP2112)) (.branch 96 (.leaf poolP2208) (.leaf poolP2304)))) (.branch 384 (.branch 192 (.branch 96 (.leaf poolP2400) (.leaf poolP2496)) (.branch 96 (.leaf poolP2592) (.leaf poolP2688))) (.branch 192 (.branch 96 (.leaf poolP2784) (.leaf poolP2880)) (.branch 96 (.leaf poolP2976) (.branch 96 (.leaf poolP3072) (.leaf poolP3168))))))) (.branch 1632 (.branch 768 (.branch 384 (.branch 192 (.branch 96 (.leaf poolP3264) (.leaf poolP3360)) (.branch 96 (.leaf poolP3456) (.leaf poolP3552))) (.branch 192 (.branch 96 (.leaf poolP3648) (.leaf poolP3744)) (.branch 96 (.leaf poolP3840) (.leaf poolP3936)))) (.branch 384 (.branch 192 (.branch 96 (.leaf poolP4032) (.leaf poolP4128)) (.branch 96 (.leaf poolP4224) (.leaf poolP4320))) (.branch 192 (.branch 96 (.leaf poolP4416) (.leaf poolP4512)) (.branch 96 (.leaf poolP4608) (.branch 96 (.leaf poolP4704) (.leaf poolP4800)))))) (.branch 768 (.branch 384 (.branch 192 (.branch 96 (.leaf poolP4896) (.leaf poolP4992)) (.branch 96 (.leaf poolP5088) (.leaf poolP5184))) (.branch 192 (.branch 96 (.leaf poolP5280) (.leaf poolP5376)) (.branch 96 (.leaf poolP5472) (.leaf poolP5568)))) (.branch 384 (.branch 192 (.branch 96 (.leaf poolP5664) (.leaf poolP5760)) (.branch 96 (.leaf poolP5856) (.leaf poolP5952))) (.branch 192 (.branch 96 (.leaf poolP6048) (.leaf poolP6144)) (.branch 96 (.leaf poolP6240) (.branch 96 (.leaf poolP6336) (.leaf poolP6432))))))))
end FixedS00R32N64
