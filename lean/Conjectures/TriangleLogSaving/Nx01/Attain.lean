import Conjectures.TriangleLogSaving.Nx01.Signals

namespace XFour
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece0 : ∀ z : Fin 184, Attains (0+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece184 : ∀ z : Fin 184, Attains (184+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece368 : ∀ z : Fin 184, Attains (368+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece552 : ∀ z : Fin 184, Attains (552+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece736 : ∀ z : Fin 184, Attains (736+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece920 : ∀ z : Fin 184, Attains (920+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece1104 : ∀ z : Fin 184, Attains (1104+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece1288 : ∀ z : Fin 184, Attains (1288+z.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
lemma piece1472 : ∀ z : Fin 1, Attains (1472+z.val) := by decide +kernel

lemma checked (n : ℕ) (hn : n < 1473) : Attains n := by
  by_cases h0 : n < 184
  · have q := piece0 ⟨n-0,by omega⟩
    change Attains (0+(n-0)) at q
    rwa [show 0+(n-0) = n by omega] at q
  by_cases h184 : n < 368
  · have q := piece184 ⟨n-184,by omega⟩
    change Attains (184+(n-184)) at q
    rwa [show 184+(n-184) = n by omega] at q
  by_cases h368 : n < 552
  · have q := piece368 ⟨n-368,by omega⟩
    change Attains (368+(n-368)) at q
    rwa [show 368+(n-368) = n by omega] at q
  by_cases h552 : n < 736
  · have q := piece552 ⟨n-552,by omega⟩
    change Attains (552+(n-552)) at q
    rwa [show 552+(n-552) = n by omega] at q
  by_cases h736 : n < 920
  · have q := piece736 ⟨n-736,by omega⟩
    change Attains (736+(n-736)) at q
    rwa [show 736+(n-736) = n by omega] at q
  by_cases h920 : n < 1104
  · have q := piece920 ⟨n-920,by omega⟩
    change Attains (920+(n-920)) at q
    rwa [show 920+(n-920) = n by omega] at q
  by_cases h1104 : n < 1288
  · have q := piece1104 ⟨n-1104,by omega⟩
    change Attains (1104+(n-1104)) at q
    rwa [show 1104+(n-1104) = n by omega] at q
  by_cases h1288 : n < 1472
  · have q := piece1288 ⟨n-1288,by omega⟩
    change Attains (1288+(n-1288)) at q
    rwa [show 1288+(n-1288) = n by omega] at q
  by_cases h1472 : n < 1473
  · have q := piece1472 ⟨n-1472,by omega⟩
    change Attains (1472+(n-1472)) at q
    rwa [show 1472+(n-1472) = n by omega] at q
  omega

end XFour
