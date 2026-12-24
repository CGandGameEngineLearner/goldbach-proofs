import Conjectures.TriangleLogSaving.Nx08.Base
/- SPDX-License-Identifier: Apache-2.0
Adapted from NC05 for NX08. See Conjectures/TriangleLogSaving/Nx08.lean for provenance. -/
-- Passes
namespace NX08Cert
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch10 : ∀ z : Fin 20, rowOK (10+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch30 : ∀ z : Fin 20, rowOK (30+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch50 : ∀ z : Fin 20, rowOK (50+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch70 : ∀ z : Fin 20, rowOK (70+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch90 : ∀ z : Fin 20, rowOK (90+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch110 : ∀ z : Fin 20, rowOK (110+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch130 : ∀ z : Fin 20, rowOK (130+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch150 : ∀ z : Fin 20, rowOK (150+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma batch170 : ∀ z : Fin 1, rowOK (170+z.val) = true := by decide +kernel
set_option maxHeartbeats 900000000 in
set_option maxRecDepth 16384 in
lemma passes : ∀ x < 171, rowOK x = true := by
  intro x hx
  by_cases h : x < 10
  · exact sample ⟨x,h⟩
  by_cases h10 : x < 30
  · have t := batch10 ⟨x-10, by omega⟩
    change rowOK (10 + (x-10)) = true at t
    rwa [show 10 + (x-10) = x by omega] at t
  by_cases h30 : x < 50
  · have t := batch30 ⟨x-30, by omega⟩
    change rowOK (30 + (x-30)) = true at t
    rwa [show 30 + (x-30) = x by omega] at t
  by_cases h50 : x < 70
  · have t := batch50 ⟨x-50, by omega⟩
    change rowOK (50 + (x-50)) = true at t
    rwa [show 50 + (x-50) = x by omega] at t
  by_cases h70 : x < 90
  · have t := batch70 ⟨x-70, by omega⟩
    change rowOK (70 + (x-70)) = true at t
    rwa [show 70 + (x-70) = x by omega] at t
  by_cases h90 : x < 110
  · have t := batch90 ⟨x-90, by omega⟩
    change rowOK (90 + (x-90)) = true at t
    rwa [show 90 + (x-90) = x by omega] at t
  by_cases h110 : x < 130
  · have t := batch110 ⟨x-110, by omega⟩
    change rowOK (110 + (x-110)) = true at t
    rwa [show 110 + (x-110) = x by omega] at t
  by_cases h130 : x < 150
  · have t := batch130 ⟨x-130, by omega⟩
    change rowOK (130 + (x-130)) = true at t
    rwa [show 130 + (x-130) = x by omega] at t
  by_cases h150 : x < 170
  · have t := batch150 ⟨x-150, by omega⟩
    change rowOK (150 + (x-150)) = true at t
    rwa [show 150 + (x-150) = x by omega] at t
  by_cases h170 : x < 190
  · have t := batch170 ⟨x-170, by omega⟩
    change rowOK (170 + (x-170)) = true at t
    rwa [show 170 + (x-170) = x by omega] at t
  omega
end NX08Cert
