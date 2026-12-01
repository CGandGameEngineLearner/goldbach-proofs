import ScaledLiteral
import FixedS00R32N64Data_L1_0
open ScaledGrid
namespace FixedS00R32N64
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def test := testAt pool.fetch expTable.fetch atanTable.fetch
end FixedS00R32N64
