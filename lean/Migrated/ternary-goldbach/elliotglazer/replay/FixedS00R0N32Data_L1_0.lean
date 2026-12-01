import ScaledData
import FixedS00R0N32Data_L0_0
import FixedS00R0N32Data_L0_1
import FixedS00R0N32Data_L0_2
import FixedS00R0N32Data_L0_3
import FixedS00R0N32Data_L0_4
import FixedS00R0N32Data_L0_5
import FixedS00R0N32Data_L0_6
open ScaledGrid
namespace FixedS00R0N32
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def expTable : Table Entry := (.branch 288 (.branch 96 (.leaf expTableP0) (.branch 96 (.leaf expTableP96) (.leaf expTableP192))) (.branch 96 (.leaf expTableP288) (.branch 96 (.leaf expTableP384) (.leaf expTableP480))))
def atanTable : Table Entry := (.branch 96 (.leaf atanTableP0) (.leaf atanTableP96))
def pool : Table Node := (.branch 1920 (.branch 960 (.branch 480 (.branch 192 (.branch 96 (.leaf poolP0) (.leaf poolP96)) (.branch 96 (.leaf poolP192) (.branch 96 (.leaf poolP288) (.leaf poolP384)))) (.branch 192 (.branch 96 (.leaf poolP480) (.leaf poolP576)) (.branch 96 (.leaf poolP672) (.branch 96 (.leaf poolP768) (.leaf poolP864))))) (.branch 480 (.branch 192 (.branch 96 (.leaf poolP960) (.leaf poolP1056)) (.branch 96 (.leaf poolP1152) (.branch 96 (.leaf poolP1248) (.leaf poolP1344)))) (.branch 192 (.branch 96 (.leaf poolP1440) (.leaf poolP1536)) (.branch 96 (.leaf poolP1632) (.branch 96 (.leaf poolP1728) (.leaf poolP1824)))))) (.branch 960 (.branch 480 (.branch 192 (.branch 96 (.leaf poolP1920) (.leaf poolP2016)) (.branch 96 (.leaf poolP2112) (.branch 96 (.leaf poolP2208) (.leaf poolP2304)))) (.branch 192 (.branch 96 (.leaf poolP2400) (.leaf poolP2496)) (.branch 96 (.leaf poolP2592) (.branch 96 (.leaf poolP2688) (.leaf poolP2784))))) (.branch 480 (.branch 192 (.branch 96 (.leaf poolP2880) (.leaf poolP2976)) (.branch 96 (.leaf poolP3072) (.branch 96 (.leaf poolP3168) (.leaf poolP3264)))) (.branch 288 (.branch 96 (.leaf poolP3360) (.branch 96 (.leaf poolP3456) (.leaf poolP3552))) (.branch 96 (.leaf poolP3648) (.branch 96 (.leaf poolP3744) (.leaf poolP3840)))))))
end FixedS00R0N32
