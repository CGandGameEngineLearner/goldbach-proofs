import Conjectures.Cuts.Refuted96fcf66a0be35d0dd3084a1.Verifier

namespace Cut43295

set_option maxHeartbeats 24000000 in
def part051to7928 : Span 7911 7928 := (Span.start 7911).step [
  11,829,131,241,37,229,23,8623,7817,229,29,1453,11,0,0,587,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to7944 : Span 7911 7944 := part051to7928.step [
  1061,1021,23,563,229,3407,11,1279,676387,67759,2237,5053273,411529,0,0,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to7955 : Span 7911 7955 := part051to7944.step [
  37,829,107,0,139,37,37,13619,0,37,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to7963 : Span 7911 7963 := part051to7955.step [
  7691171,130699,11,0,0,53,127,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to7973 : Span 7911 7973 := part051to7963.step [
  14948161,0,11,9277,47,1420919,629921,107,7,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to7982 : Span 7911 7982 := part051to7973.step [
  37061,0,12541,281,11,11,0,67,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to8004 : Span 7911 8004 := part051to7982.step [
  167,11,6449,69941,1087,31,441887,932609,38501,1129,149,4243,0,751,23,0,44765173,191,23,0,8599,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to8011 : Span 7911 8011 := part051to8004.step [
  0,911,10939,23,131,83,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to8015 : Span 7911 8015 := part051to8011.step [
  0,809,1039,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to8025 : Span 7911 8025 := part051to8015.step [
  1453,11,1153,107,0,7,131,0,328327,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to8037 : Span 7911 8037 := part051to8025.step [
  29,19727,29,0,0,264091,53,131,11,54319,4943,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051to8060 : Span 7911 8060 := part051to8037.step [
  0,11,0,1279,765059,2161,2383,677,14173,211,0,199,47,547,17047297,29,433,29,283,23,81163,107,0] (by decide +kernel)

set_option maxHeartbeats 24000000 in
def part051 : Span 7911 8065 := part051to8060.step [
  271,39139,3631,0,0] (by decide +kernel)

end Cut43295
