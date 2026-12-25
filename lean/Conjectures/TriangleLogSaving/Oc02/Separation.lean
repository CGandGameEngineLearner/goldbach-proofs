import Conjectures.TriangleLogSaving.Oc02.Design

namespace OC02Cert
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch10 : ∀ z : Fin 10, rowOK (10+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch20 : ∀ z : Fin 10, rowOK (20+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch30 : ∀ z : Fin 10, rowOK (30+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch40 : ∀ z : Fin 10, rowOK (40+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch50 : ∀ z : Fin 12, rowOK (50+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch62 : ∀ z : Fin 13, rowOK (62+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch75 : ∀ z : Fin 15, rowOK (75+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch90 : ∀ z : Fin 16, rowOK (90+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch106 : ∀ z : Fin 19, rowOK (106+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch125 : ∀ z : Fin 23, rowOK (125+z.val) = true := by decide +kernel
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 16384 in
lemma batch148 : ∀ z : Fin 23, rowOK (148+z.val) = true := by decide +kernel
lemma passes : ∀ x < 171, rowOK x = true := by
  intro x hx
  by_cases h : x < 10
  · exact batch0 ⟨x,h⟩
  by_cases h10 : x < 20
  · have t := batch10 ⟨x-10, by omega⟩
    change rowOK (10 + (x-10)) = true at t
    rwa [show 10 + (x-10) = x by omega] at t
  by_cases h20 : x < 30
  · have t := batch20 ⟨x-20, by omega⟩
    change rowOK (20 + (x-20)) = true at t
    rwa [show 20 + (x-20) = x by omega] at t
  by_cases h30 : x < 40
  · have t := batch30 ⟨x-30, by omega⟩
    change rowOK (30 + (x-30)) = true at t
    rwa [show 30 + (x-30) = x by omega] at t
  by_cases h40 : x < 50
  · have t := batch40 ⟨x-40, by omega⟩
    change rowOK (40 + (x-40)) = true at t
    rwa [show 40 + (x-40) = x by omega] at t
  by_cases h50 : x < 62
  · have t := batch50 ⟨x-50, by omega⟩
    change rowOK (50 + (x-50)) = true at t
    rwa [show 50 + (x-50) = x by omega] at t
  by_cases h62 : x < 75
  · have t := batch62 ⟨x-62, by omega⟩
    change rowOK (62 + (x-62)) = true at t
    rwa [show 62 + (x-62) = x by omega] at t
  by_cases h75 : x < 90
  · have t := batch75 ⟨x-75, by omega⟩
    change rowOK (75 + (x-75)) = true at t
    rwa [show 75 + (x-75) = x by omega] at t
  by_cases h90 : x < 106
  · have t := batch90 ⟨x-90, by omega⟩
    change rowOK (90 + (x-90)) = true at t
    rwa [show 90 + (x-90) = x by omega] at t
  by_cases h106 : x < 125
  · have t := batch106 ⟨x-106, by omega⟩
    change rowOK (106 + (x-106)) = true at t
    rwa [show 106 + (x-106) = x by omega] at t
  by_cases h125 : x < 148
  · have t := batch125 ⟨x-125, by omega⟩
    change rowOK (125 + (x-125)) = true at t
    rwa [show 125 + (x-125) = x by omega] at t
  by_cases h148 : x < 171
  · have t := batch148 ⟨x-148, by omega⟩
    change rowOK (148 + (x-148)) = true at t
    rwa [show 148 + (x-148) = x by omega] at t
  omega
end OC02Cert
