import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part012to1772 : Span 1765 1772 := (Span.start 1765).step [
  0,263,4157,23,11149,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1789 : Span 1765 1789 := part012to1772.step [
  7,47042753,2147099,61,11,11,11,2250709,0,23,107,6344087,29,17327,53,34502807,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1795 : Span 1765 1795 := part012to1789.step [
  0,947,11,180623,5953,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1803 : Span 1765 1803 := part012to1795.step [
  0,11,11,107,11,0,1471,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1814 : Span 1765 1814 := part012to1803.step [
  47,29,487,37957,1457783,7,0,55691,0,79,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1824 : Span 1765 1824 := part012to1814.step [
  2939,2393,0,1171,409,8047327,189743,137,4517,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1838 : Span 1765 1838 := part012to1824.step [
  33071,98244319,37,2047819,10247,431,0,1187,679403,272171,7741,0,173,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1863 : Span 1765 1863 := part012to1838.step [
  10194857,0,19,5702483,1409,345773,0,107,379,23,269,15973,1327,2293,167,524287,6943351,751,28869989,11,947,23,137,71,
  0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1873 : Span 1765 1873 := part012to1863.step [
  29,91411,1087,23,2111,0,211,137,29,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012to1880 : Span 1765 1880 := part012to1873.step [
  293,17929,29,0,11,1753,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part012 : Span 1765 1882 := part012to1880.step [
  461,0] (by decide +kernel)

end Cut43295
