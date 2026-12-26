import Conjectures.Collatz.AdjacentHittingDifferences.Leaves0
import Conjectures.Collatz.AdjacentHittingDifferences.Leaves1
import Conjectures.Collatz.AdjacentHittingDifferences.Leaves2
import Conjectures.Collatz.AdjacentHittingDifferences.Leaves3
import Conjectures.Collatz.AdjacentHittingDifferences.Leaves4
import Conjectures.Collatz.AdjacentHittingDifferences.Tiling

-- HighLeafData
section
namespace FirstStops.High
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def highBits : Nat := (paste 16 16384 (paste 16 8192 highBitsPart0 highBitsPart1) (paste 16 8192 highBitsPart2 highBitsPart3))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem highBitsOk : SoundHigh 0 32768 highBits := ((highBitsPart0Ok.join highBitsPart1Ok).join (highBitsPart2Ok.join highBitsPart3Ok))
end FirstStops.High
end

-- PriceStart
section
namespace FirstStops.High
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem viaWindow {u i e : Nat} (V b : Nat)
    (hr : Window.run ⟨lowBits,highBits,u,V⟩ b = true)
    (hi : Nat.ble i sky.n && Nat.ble (sky.level i) (V*512))
    (hp : verifiedPrice b e=true) : Quote sky u i e :=
  giveQuote (Window.caps _ ⟨lowBitsOk,highBitsOk⟩ hr) hi hp
end FirstStops.High
end
