import Conjectures.TriangleLogSaving.Oa03.Alt

open Finset WOa01
namespace WOa03

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep100 : sweep 1 0 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep101 : sweep 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep102 : sweepAlt 1 0 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep103 : sweep 1 0 3 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep110 : sweep 1 1 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep111 : sweep 1 1 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep112 : sweep 1 1 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep113 : sweep 1 1 3 = true := by decide +kernel


end WOa03
