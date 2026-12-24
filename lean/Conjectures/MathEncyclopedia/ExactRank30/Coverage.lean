import Conjectures.MathEncyclopedia.ExactRank30.PrimeTable
import Conjectures.MathEncyclopedia.ExactRank30.Dictionary
import Conjectures.MathEncyclopedia.ExactRank30.R00
import Conjectures.MathEncyclopedia.ExactRank30.R01
import Conjectures.MathEncyclopedia.ExactRank30.R02
import Conjectures.MathEncyclopedia.ExactRank30.R03
import Conjectures.MathEncyclopedia.ExactRank30.R04
import Conjectures.MathEncyclopedia.ExactRank30.R05
import Conjectures.MathEncyclopedia.ExactRank30.R06
import Conjectures.MathEncyclopedia.ExactRank30.R07
import Conjectures.MathEncyclopedia.ExactRank30.R08
import Conjectures.MathEncyclopedia.ExactRank30.R09

namespace Elkies30.Cert.Stored
def sources : Tree := (.n (.n (.n (.n (.n cv0 cv1) (.n cv2 cv3)) (.n (.n cv4 cv5) (.n cv6 cv7))) (.n (.n (.n cv8 cv9) (.n cv10 cv11)) (.n (.n cv12 cv13) (.n cv14 cv15)))) (.n (.n (.n (.n cv16 cv17) (.n cv18 cv19)) (.n (.n cv20 cv21) (.n cv22 cv23))) (.n (.n (.n cv24 cv25) (.n cv26 cv27)) (.n (.n cv28 cv29) (.n cv30 cv31)))))
def badSources : List Nat := [38409, 9374, 9366, 49971, 3, 4, 9367, 49970, 38410, 9368, 38411, 9369, 49969, 1, 49968, 2, 49967, 13280, 38412, 9378, 38413, 9381, 49966, 0]
theorem badAll : badHits cfg.nCol cc badSources = true := by decide +kernel
theorem cover0 : hits cfg.nCol cc PTable.entry sources 0 1024 = true := by decide +kernel
theorem cover1024 : hits cfg.nCol cc PTable.entry sources 1024 1024 = true := by decide +kernel
theorem cover2048 : hits cfg.nCol cc PTable.entry sources 2048 1024 = true := by decide +kernel
theorem cover3072 : hits cfg.nCol cc PTable.entry sources 3072 1024 = true := by decide +kernel
theorem cover4096 : hits cfg.nCol cc PTable.entry sources 4096 1024 = true := by decide +kernel
theorem cover5120 : hits cfg.nCol cc PTable.entry sources 5120 1024 = true := by decide +kernel
theorem cover6144 : hits cfg.nCol cc PTable.entry sources 6144 1024 = true := by decide +kernel
theorem cover7168 : hits cfg.nCol cc PTable.entry sources 7168 1024 = true := by decide +kernel
theorem cover8192 : hits cfg.nCol cc PTable.entry sources 8192 1024 = true := by decide +kernel
theorem cover9216 : hits cfg.nCol cc PTable.entry sources 9216 1024 = true := by decide +kernel
theorem cover10240 : hits cfg.nCol cc PTable.entry sources 10240 1024 = true := by decide +kernel
theorem cover11264 : hits cfg.nCol cc PTable.entry sources 11264 1024 = true := by decide +kernel
theorem cover12288 : hits cfg.nCol cc PTable.entry sources 12288 1024 = true := by decide +kernel
theorem cover13312 : hits cfg.nCol cc PTable.entry sources 13312 1024 = true := by decide +kernel
theorem cover14336 : hits cfg.nCol cc PTable.entry sources 14336 1024 = true := by decide +kernel
theorem cover15360 : hits cfg.nCol cc PTable.entry sources 15360 1024 = true := by decide +kernel
theorem cover16384 : hits cfg.nCol cc PTable.entry sources 16384 1024 = true := by decide +kernel
theorem cover17408 : hits cfg.nCol cc PTable.entry sources 17408 1024 = true := by decide +kernel
theorem cover18432 : hits cfg.nCol cc PTable.entry sources 18432 1024 = true := by decide +kernel
theorem cover19456 : hits cfg.nCol cc PTable.entry sources 19456 1024 = true := by decide +kernel
theorem cover20480 : hits cfg.nCol cc PTable.entry sources 20480 1024 = true := by decide +kernel
theorem cover21504 : hits cfg.nCol cc PTable.entry sources 21504 1024 = true := by decide +kernel
theorem cover22528 : hits cfg.nCol cc PTable.entry sources 22528 1024 = true := by decide +kernel
theorem cover23552 : hits cfg.nCol cc PTable.entry sources 23552 1024 = true := by decide +kernel
theorem cover24576 : hits cfg.nCol cc PTable.entry sources 24576 1024 = true := by decide +kernel
theorem cover25600 : hits cfg.nCol cc PTable.entry sources 25600 1024 = true := by decide +kernel
theorem cover26624 : hits cfg.nCol cc PTable.entry sources 26624 1024 = true := by decide +kernel
theorem cover27648 : hits cfg.nCol cc PTable.entry sources 27648 1024 = true := by decide +kernel
theorem cover28672 : hits cfg.nCol cc PTable.entry sources 28672 1024 = true := by decide +kernel
theorem cover29696 : hits cfg.nCol cc PTable.entry sources 29696 1024 = true := by decide +kernel
theorem cover30720 : hits cfg.nCol cc PTable.entry sources 30720 1024 = true := by decide +kernel
theorem cover31744 : hits cfg.nCol cc PTable.entry sources 31744 1024 = true := by decide +kernel
theorem cover32768 : hits cfg.nCol cc PTable.entry sources 32768 1024 = true := by decide +kernel
theorem cover33792 : hits cfg.nCol cc PTable.entry sources 33792 1024 = true := by decide +kernel
theorem cover34816 : hits cfg.nCol cc PTable.entry sources 34816 1024 = true := by decide +kernel
theorem cover35840 : hits cfg.nCol cc PTable.entry sources 35840 1024 = true := by decide +kernel
theorem cover36864 : hits cfg.nCol cc PTable.entry sources 36864 1024 = true := by decide +kernel
theorem cover37888 : hits cfg.nCol cc PTable.entry sources 37888 1024 = true := by decide +kernel
theorem cover38912 : hits cfg.nCol cc PTable.entry sources 38912 1024 = true := by decide +kernel
theorem cover39936 : hits cfg.nCol cc PTable.entry sources 39936 1024 = true := by decide +kernel
theorem cover40960 : hits cfg.nCol cc PTable.entry sources 40960 1024 = true := by decide +kernel
theorem cover41984 : hits cfg.nCol cc PTable.entry sources 41984 1024 = true := by decide +kernel
theorem cover43008 : hits cfg.nCol cc PTable.entry sources 43008 269 = true := by decide +kernel
end Elkies30.Cert.Stored
