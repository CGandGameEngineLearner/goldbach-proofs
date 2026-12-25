import Conjectures.TriangleLogSaving.Oa03.Graph

open Finset WOa01
namespace WOa03

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep000 : sweep 0 0 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep001 : sweep 0 0 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep002 : sweep 0 0 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep003 : sweep 0 0 3 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep010 : sweep 0 1 0 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep011 : sweep 0 1 1 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep012 : sweep 0 1 2 = true := by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 32768 in
lemma sweep013 : sweep 0 1 3 = true := by decide +kernel


end WOa03
