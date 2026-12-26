import Conjectures.Collatz.AdjacentHittingDifferences.Block0
import Conjectures.Collatz.AdjacentHittingDifferences.Block1
import Conjectures.Collatz.AdjacentHittingDifferences.Block2
import Conjectures.Collatz.AdjacentHittingDifferences.Block3
import Conjectures.Collatz.AdjacentHittingDifferences.Block4
import Conjectures.Collatz.AdjacentHittingDifferences.Block5
import Conjectures.Collatz.AdjacentHittingDifferences.Block6
import Conjectures.Collatz.AdjacentHittingDifferences.Block7
import Conjectures.Collatz.AdjacentHittingDifferences.Block8
import Conjectures.Collatz.AdjacentHittingDifferences.Row11
import Conjectures.Collatz.AdjacentHittingDifferences.Row12
import Conjectures.Collatz.AdjacentHittingDifferences.Row13
import Conjectures.Collatz.AdjacentHittingDifferences.Row14
import Conjectures.Collatz.AdjacentHittingDifferences.Row15
import Conjectures.Collatz.AdjacentHittingDifferences.Row16
import Conjectures.Collatz.AdjacentHittingDifferences.Row17

-- BudgetPaid
section
namespace FirstStops.High
open FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def amounts : Nat → Column
  | 11 => amount11
  | 12 => amount12
  | 13 => amount13
  | 14 => amount14
  | 15 => amount15
  | 16 => amount16
  | 17 => amount17
  | 18 => amount18
  | 19 => amount19
  | 20 => amount20
  | 21 => amount21
  | 22 => amount22
  | 23 => amount23
  | 24 => amount24
  | 25 => amount25
  | 26 => amount26
  | 27 => amount27
  | 28 => amount28
  | 29 => amount29
  | 30 => amount30
  | 31 => amount31
  | 32 => amount32
  | 33 => amount33
  | 34 => amount34
  | 35 => amount35
  | 36 => amount36
  | 37 => amount37
  | 38 => amount38
  | 39 => amount39
  | 40 => amount40
  | 41 => amount41
  | 42 => amount42
  | 43 => amount43
  | 44 => amount44
  | 45 => amount45
  | 46 => amount46
  | 47 => amount47
  | 48 => amount48
  | 49 => amount49
  | 50 => amount50
  | 51 => amount51
  | 52 => amount52
  | 53 => amount53
  | 54 => amount54
  | 55 => amount55
  | 56 => amount56
  | 57 => amount57
  | 58 => amount58
  | 59 => amount59
  | 60 => amount60
  | 61 => amount61
  | 62 => amount62
  | 63 => amount63
  | 64 => amount64
  | 65 => amount65
  | 66 => amount66
  | 67 => amount67
  | 68 => amount68
  | 69 => amount69
  | 70 => amount70
  | 71 => amount71
  | 72 => amount72
  | 73 => amount73
  | 74 => amount74
  | 75 => amount75
  | 76 => amount76
  | 77 => amount77
  | 78 => amount78
  | 79 => amount79
  | _ => amount11
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem paidRows : ∀ u, 11≤u → u≤sky.cap → checkPair sky book u (amounts u) (amounts (sky.next u))=true :=
  (splitInterval (m:=45)
  (splitInterval (m:=28)
   (splitInterval (m:=19)
    (splitInterval (m:=15)
     (splitInterval (m:=13)
      (splitInterval (m:=12)
       (splitInterval (m:=11)
        (singleInterval (a:=11) pay11)
        (singleInterval (a:=12) pay12))
       (singleInterval (a:=13) pay13))
      (splitInterval (m:=14)
       (singleInterval (a:=14) pay14)
       (singleInterval (a:=15) pay15)))
     (splitInterval (m:=17)
      (splitInterval (m:=16)
       (singleInterval (a:=16) pay16)
       (singleInterval (a:=17) pay17))
      (splitInterval (m:=18)
       (singleInterval (a:=18) pay18)
       (singleInterval (a:=19) pay19))))
    (splitInterval (m:=24)
     (splitInterval (m:=22)
      (splitInterval (m:=21)
       (splitInterval (m:=20)
        (singleInterval (a:=20) pay20)
        (singleInterval (a:=21) pay21))
       (singleInterval (a:=22) pay22))
      (splitInterval (m:=23)
       (singleInterval (a:=23) pay23)
       (singleInterval (a:=24) pay24)))
     (splitInterval (m:=26)
      (splitInterval (m:=25)
       (singleInterval (a:=25) pay25)
       (singleInterval (a:=26) pay26))
      (splitInterval (m:=27)
       (singleInterval (a:=27) pay27)
       (singleInterval (a:=28) pay28)))))
   (splitInterval (m:=37)
    (splitInterval (m:=33)
     (splitInterval (m:=31)
      (splitInterval (m:=30)
       (splitInterval (m:=29)
        (singleInterval (a:=29) pay29)
        (singleInterval (a:=30) pay30))
       (singleInterval (a:=31) pay31))
      (splitInterval (m:=32)
       (singleInterval (a:=32) pay32)
       (singleInterval (a:=33) pay33)))
     (splitInterval (m:=35)
      (splitInterval (m:=34)
       (singleInterval (a:=34) pay34)
       (singleInterval (a:=35) pay35))
      (splitInterval (m:=36)
       (singleInterval (a:=36) pay36)
       (singleInterval (a:=37) pay37))))
    (splitInterval (m:=41)
     (splitInterval (m:=39)
      (splitInterval (m:=38)
       (singleInterval (a:=38) pay38)
       (singleInterval (a:=39) pay39))
      (splitInterval (m:=40)
       (singleInterval (a:=40) pay40)
       (singleInterval (a:=41) pay41)))
     (splitInterval (m:=43)
      (splitInterval (m:=42)
       (singleInterval (a:=42) pay42)
       (singleInterval (a:=43) pay43))
      (splitInterval (m:=44)
       (singleInterval (a:=44) pay44)
       (singleInterval (a:=45) pay45))))))
  (splitInterval (m:=62)
   (splitInterval (m:=54)
    (splitInterval (m:=50)
     (splitInterval (m:=48)
      (splitInterval (m:=47)
       (splitInterval (m:=46)
        (singleInterval (a:=46) pay46)
        (singleInterval (a:=47) pay47))
       (singleInterval (a:=48) pay48))
      (splitInterval (m:=49)
       (singleInterval (a:=49) pay49)
       (singleInterval (a:=50) pay50)))
     (splitInterval (m:=52)
      (splitInterval (m:=51)
       (singleInterval (a:=51) pay51)
       (singleInterval (a:=52) pay52))
      (splitInterval (m:=53)
       (singleInterval (a:=53) pay53)
       (singleInterval (a:=54) pay54))))
    (splitInterval (m:=58)
     (splitInterval (m:=56)
      (splitInterval (m:=55)
       (singleInterval (a:=55) pay55)
       (singleInterval (a:=56) pay56))
      (splitInterval (m:=57)
       (singleInterval (a:=57) pay57)
       (singleInterval (a:=58) pay58)))
     (splitInterval (m:=60)
      (splitInterval (m:=59)
       (singleInterval (a:=59) pay59)
       (singleInterval (a:=60) pay60))
      (splitInterval (m:=61)
       (singleInterval (a:=61) pay61)
       (singleInterval (a:=62) pay62)))))
   (splitInterval (m:=71)
    (splitInterval (m:=67)
     (splitInterval (m:=65)
      (splitInterval (m:=64)
       (splitInterval (m:=63)
        (singleInterval (a:=63) pay63)
        (singleInterval (a:=64) pay64))
       (singleInterval (a:=65) pay65))
      (splitInterval (m:=66)
       (singleInterval (a:=66) pay66)
       (singleInterval (a:=67) pay67)))
     (splitInterval (m:=69)
      (splitInterval (m:=68)
       (singleInterval (a:=68) pay68)
       (singleInterval (a:=69) pay69))
      (splitInterval (m:=70)
       (singleInterval (a:=70) pay70)
       (singleInterval (a:=71) pay71))))
    (splitInterval (m:=75)
     (splitInterval (m:=73)
      (splitInterval (m:=72)
       (singleInterval (a:=72) pay72)
       (singleInterval (a:=73) pay73))
      (splitInterval (m:=74)
       (singleInterval (a:=74) pay74)
       (singleInterval (a:=75) pay75)))
     (splitInterval (m:=77)
      (splitInterval (m:=76)
       (singleInterval (a:=76) pay76)
       (singleInterval (a:=77) pay77))
      (splitInterval (m:=78)
       (singleInterval (a:=78) pay78)
       (singleInterval (a:=79) pay79)))))))
end FirstStops.High
end

-- AreaAll
section
namespace FirstStops.High
open FirstStops.High.Vector
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def costs : Nat → Column
  | 11 => costs11
  | 12 => costs12
  | 13 => costs13
  | 14 => costs14
  | 15 => costs15
  | 16 => costs16
  | 17 => costs17
  | _ => costs11
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem cacheGood : ready sky (rowBook amounts) (rowBook costs) :=
  (splitInterval (m:=14)
  (splitInterval (m:=12)
   (splitInterval (m:=11)
    (singleInterval (a:=11) area11)
    (singleInterval (a:=12) area12))
   (splitInterval (m:=13)
    (singleInterval (a:=13) area13)
    (singleInterval (a:=14) area14)))
  (splitInterval (m:=16)
   (splitInterval (m:=15)
    (singleInterval (a:=15) area15)
    (singleInterval (a:=16) area16))
   (singleInterval (a:=17) area17)))
end FirstStops.High
end
