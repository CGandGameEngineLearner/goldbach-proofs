import Conjectures.TriangleLogSaving.Oa03.Graph

open Finset WOa01
namespace WOa03

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep120 : sweep 1 2 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep121 : sweep 1 2 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep122 : sweep 1 2 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep123 : sweep 1 2 3 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep130 : sweep 1 3 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep131 : sweep 1 3 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep132 : sweep 1 3 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep133 : sweep 1 3 3 = true := by decide +kernel


end WOa03
