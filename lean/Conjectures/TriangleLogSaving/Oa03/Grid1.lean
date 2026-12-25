import Conjectures.TriangleLogSaving.Oa03.Graph

open Finset WOa01
namespace WOa03

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep020 : sweep 0 2 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep021 : sweep 0 2 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep022 : sweep 0 2 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep023 : sweep 0 2 3 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep030 : sweep 0 3 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep031 : sweep 0 3 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep032 : sweep 0 3 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep033 : sweep 0 3 3 = true := by decide +kernel


end WOa03
