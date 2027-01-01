import Mathlib
import Conjectures.TriangleLogSaving.Gk04.CertChecker
import Conjectures.TriangleLogSaving.Gk04.Targets
import Conjectures.TriangleLogSaving.Gk04.ExtraCerts0
import Conjectures.TriangleLogSaving.Gk04.ExtraCerts1
import Conjectures.TriangleLogSaving.Gk04.ExtraCerts2
import Conjectures.TriangleLogSaving.Gk04.ExtraCerts3
import Conjectures.TriangleLogSaving.Gk04.ExtraCerts4
import Conjectures.TriangleLogSaving.Gk04.LossCerts0
import Conjectures.TriangleLogSaving.Gk04.TreeCert01
import Conjectures.TriangleLogSaving.Gk04.TreeCert02
import Conjectures.TriangleLogSaving.Gk04.TreeCert03
import Conjectures.TriangleLogSaving.Gk04.TreeCert04
import Conjectures.TriangleLogSaving.Gk04.TreeCert05
import Conjectures.TriangleLogSaving.Gk04.TreeCert06
import Conjectures.TriangleLogSaving.Gk04.TreeCert07
import Conjectures.TriangleLogSaving.Gk04.TreeCert08
import Conjectures.TriangleLogSaving.Gk04.TreeCert09
import Conjectures.TriangleLogSaving.Gk04.TreeCert10
import Conjectures.TriangleLogSaving.Gk04.TreeCert11
import Conjectures.TriangleLogSaving.Gk04.TreeCert12
import Conjectures.TriangleLogSaving.Gk04.TreeCert13
import Conjectures.TriangleLogSaving.Gk04.TreeCert14
import Conjectures.TriangleLogSaving.Gk04.TreeCert15
import Conjectures.TriangleLogSaving.Gk04.TreeCert16
import Conjectures.TriangleLogSaving.Gk04.TreeCert17
import Conjectures.TriangleLogSaving.Gk04.TreeCert18
import Conjectures.TriangleLogSaving.Gk04.TreeCert19
import Conjectures.TriangleLogSaving.Gk04.TreeCert20
import Conjectures.TriangleLogSaving.Gk04.TreeCert21
import Conjectures.TriangleLogSaving.Gk04.TreeCert22
import Conjectures.TriangleLogSaving.Gk04.TreeCert23
import Conjectures.TriangleLogSaving.Gk04.TreeCert24
import Conjectures.TriangleLogSaving.Gk04.TreeCert25
import Conjectures.TriangleLogSaving.Gk04.TreeCert26
import Conjectures.TriangleLogSaving.Gk04.TreeCert27
import Conjectures.TriangleLogSaving.Gk04.TreeCert28
import Conjectures.TriangleLogSaving.Gk04.TreeCert29
import Conjectures.TriangleLogSaving.Gk04.TreeCert30
import Conjectures.TriangleLogSaving.Gk04.TreeCert31
import Conjectures.TriangleLogSaving.Gk04.TreeCert32
import Conjectures.TriangleLogSaving.Gk04.TreeCert33
import Conjectures.TriangleLogSaving.Gk04.TreeCert34
import Conjectures.TriangleLogSaving.Gk04.TreeCert35
import Conjectures.TriangleLogSaving.Gk04.TreeCert36
import Conjectures.TriangleLogSaving.Gk04.TreeCert37
import Conjectures.TriangleLogSaving.Gk04.TreeCert38
import Conjectures.TriangleLogSaving.Gk04.TreeCert39
import Conjectures.TriangleLogSaving.Gk04.TreeCert40
import Conjectures.TriangleLogSaving.Gk04.TreeCert41
import Conjectures.TriangleLogSaving.Gk04.TreeCert42
import Conjectures.TriangleLogSaving.Gk04.TreeCert43
import Conjectures.TriangleLogSaving.Gk04.TreeCert44
import Conjectures.TriangleLogSaving.Gk04.TreeCert45
import Conjectures.TriangleLogSaving.Gk04.TreeCert46
import Conjectures.TriangleLogSaving.Gk04.TreeCert47
import Conjectures.TriangleLogSaving.Gk04.TreeCertCombB0

namespace Gk04

private lemma extraK0_exists_cert_c0 (hs : Int) (hhs : hs ∈ hsChunk0) (m : Nat) (h : m ∈ extraK0ByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ c.fBits = [] ∧ checkExtraCert c = true := by
  fin_cases hhs
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · have hm : ((-91 : Int), m) ∈ ex_m91_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m91_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m91_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m91_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-88 : Int), m) ∈ ex_m88_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m88_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m88_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m88_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-85 : Int), m) ∈ ex_m85_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m85_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m85_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m85_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-82 : Int), m) ∈ ex_m82_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m82_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m82_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m82_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-81 : Int), m) ∈ ex_m81_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m81_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m81_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m81_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-78 : Int), m) ∈ ex_m78_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m78_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m78_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m78_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-76 : Int), m) ∈ ex_m76_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m76_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m76_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m76_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-73 : Int), m) ∈ ex_m73_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m73_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m73_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m73_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-72 : Int), m) ∈ ex_m72_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m72_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m72_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m72_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-70 : Int), m) ∈ ex_m70_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m70_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m70_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m70_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-69 : Int), m) ∈ ex_m69_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m69_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m69_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m69_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-67 : Int), m) ∈ ex_m67_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m67_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m67_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m67_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · have hm : ((-63 : Int), m) ∈ ex_m63_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m63_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m63_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m63_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-60 : Int), m) ∈ ex_m60_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m60_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m60_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m60_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-55 : Int), m) ∈ ex_m55_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m55_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m55_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m55_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-52 : Int), m) ∈ ex_m52_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m52_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m52_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m52_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-51 : Int), m) ∈ ex_m51_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m51_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m51_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m51_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-49 : Int), m) ∈ ex_m49_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m49_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m49_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m49_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-48 : Int), m) ∈ ex_m48_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m48_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m48_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m48_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩

private lemma extraK0_exists_cert_c1 (hs : Int) (hhs : hs ∈ hsChunk1) (m : Nat) (h : m ∈ extraK0ByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ c.fBits = [] ∧ checkExtraCert c = true := by
  fin_cases hhs
  · have hm : ((-46 : Int), m) ∈ ex_m46_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m46_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m46_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m46_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-45 : Int), m) ∈ ex_m45_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m45_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m45_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m45_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-42 : Int), m) ∈ ex_m42_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m42_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m42_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m42_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-40 : Int), m) ∈ ex_m40_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m40_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m40_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m40_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-39 : Int), m) ∈ ex_m39_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m39_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m39_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m39_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-37 : Int), m) ∈ ex_m37_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m37_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m37_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m37_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-36 : Int), m) ∈ ex_m36_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m36_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m36_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m36_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-34 : Int), m) ∈ ex_m34_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m34_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m34_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m34_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-33 : Int), m) ∈ ex_m33_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m33_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m33_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m33_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-31 : Int), m) ∈ ex_m31_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m31_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m31_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m31_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-30 : Int), m) ∈ ex_m30_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m30_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m30_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m30_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-28 : Int), m) ∈ ex_m28_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m28_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m28_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m28_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-27 : Int), m) ∈ ex_m27_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m27_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m27_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m27_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-25 : Int), m) ∈ ex_m25_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m25_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m25_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m25_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-22 : Int), m) ∈ ex_m22_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m22_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m22_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m22_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-21 : Int), m) ∈ ex_m21_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m21_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m21_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m21_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-19 : Int), m) ∈ ex_m19_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m19_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m19_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m19_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-18 : Int), m) ∈ ex_m18_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m18_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m18_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m18_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-16 : Int), m) ∈ ex_m16_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m16_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m16_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m16_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-15 : Int), m) ∈ ex_m15_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m15_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m15_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m15_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-13 : Int), m) ∈ ex_m13_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m13_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m13_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m13_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-12 : Int), m) ∈ ex_m12_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m12_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m12_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m12_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-10 : Int), m) ∈ ex_m10_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m10_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m10_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m10_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-9 : Int), m) ∈ ex_m9_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m9_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m9_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m9_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-7 : Int), m) ∈ ex_m7_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m7_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m7_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m7_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((-4 : Int), m) ∈ ex_m4_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m4_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m4_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m4_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-3 : Int), m) ∈ ex_m3_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m3_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m3_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m3_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((-1 : Int), m) ∈ ex_m1_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m1_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m1_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_m1_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((2 : Int), m) ∈ ex_p2_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p2_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p2_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p2_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((3 : Int), m) ∈ ex_p3_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p3_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p3_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p3_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((5 : Int), m) ∈ ex_p5_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p5_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p5_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p5_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩

private lemma extraK0_exists_cert_c2 (hs : Int) (hhs : hs ∈ hsChunk2) (m : Nat) (h : m ∈ extraK0ByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ c.fBits = [] ∧ checkExtraCert c = true := by
  fin_cases hhs
  · have hm : ((6 : Int), m) ∈ ex_p6_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p6_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p6_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p6_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((8 : Int), m) ∈ ex_p8_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p8_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p8_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p8_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((9 : Int), m) ∈ ex_p9_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p9_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p9_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p9_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((11 : Int), m) ∈ ex_p11_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p11_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p11_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p11_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((12 : Int), m) ∈ ex_p12_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p12_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p12_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p12_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((14 : Int), m) ∈ ex_p14_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p14_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p14_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p14_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((15 : Int), m) ∈ ex_p15_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p15_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p15_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p15_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((17 : Int), m) ∈ ex_p17_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p17_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p17_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p17_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((20 : Int), m) ∈ ex_p20_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p20_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p20_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p20_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((21 : Int), m) ∈ ex_p21_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p21_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p21_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p21_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((23 : Int), m) ∈ ex_p23_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p23_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p23_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p23_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((24 : Int), m) ∈ ex_p24_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p24_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p24_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p24_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((26 : Int), m) ∈ ex_p26_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p26_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p26_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p26_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((27 : Int), m) ∈ ex_p27_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p27_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p27_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p27_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((29 : Int), m) ∈ ex_p29_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p29_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p29_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p29_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((30 : Int), m) ∈ ex_p30_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p30_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p30_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p30_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((32 : Int), m) ∈ ex_p32_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p32_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p32_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p32_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((33 : Int), m) ∈ ex_p33_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p33_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p33_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p33_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((35 : Int), m) ∈ ex_p35_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p35_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p35_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p35_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((36 : Int), m) ∈ ex_p36_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p36_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p36_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p36_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((38 : Int), m) ∈ ex_p38_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p38_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p38_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p38_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((39 : Int), m) ∈ ex_p39_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p39_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p39_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p39_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((41 : Int), m) ∈ ex_p41_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p41_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p41_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p41_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((42 : Int), m) ∈ ex_p42_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p42_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p42_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p42_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((44 : Int), m) ∈ ex_p44_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p44_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p44_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p44_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((45 : Int), m) ∈ ex_p45_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p45_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p45_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p45_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((48 : Int), m) ∈ ex_p48_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p48_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p48_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p48_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((50 : Int), m) ∈ ex_p50_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p50_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p50_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p50_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((51 : Int), m) ∈ ex_p51_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p51_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p51_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p51_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((54 : Int), m) ∈ ex_p54_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p54_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p54_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p54_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((56 : Int), m) ∈ ex_p56_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p56_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p56_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p56_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩

private lemma extraK0_exists_cert_c3 (hs : Int) (hhs : hs ∈ hsChunk3) (m : Nat) (h : m ∈ extraK0ByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ c.fBits = [] ∧ checkExtraCert c = true := by
  fin_cases hhs
  · have hm : ((57 : Int), m) ∈ ex_p57_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p57_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p57_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p57_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((59 : Int), m) ∈ ex_p59_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p59_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p59_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p59_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((62 : Int), m) ∈ ex_p62_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p62_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p62_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p62_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((63 : Int), m) ∈ ex_p63_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p63_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p63_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p63_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((65 : Int), m) ∈ ex_p65_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p65_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p65_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p65_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((66 : Int), m) ∈ ex_p66_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p66_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p66_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p66_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((68 : Int), m) ∈ ex_p68_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p68_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p68_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p68_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((71 : Int), m) ∈ ex_p71_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p71_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p71_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p71_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((72 : Int), m) ∈ ex_p72_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p72_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p72_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p72_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((75 : Int), m) ∈ ex_p75_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p75_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p75_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p75_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((77 : Int), m) ∈ ex_p77_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p77_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p77_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p77_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((78 : Int), m) ∈ ex_p78_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p78_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p78_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p78_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((81 : Int), m) ∈ ex_p81_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p81_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p81_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p81_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · have hm : ((86 : Int), m) ∈ ex_p86_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p86_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p86_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p86_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((87 : Int), m) ∈ ex_p87_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p87_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p87_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p87_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · have hm : ((90 : Int), m) ∈ ex_p90_k0.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p90_k0_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p90_k0_ok c hcMem
    have hcK0 := List.all_eq_true.mp ex_p90_k0_k0 c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, List.isEmpty_iff.mp hcK0, hcOk⟩
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h
  · simp [extraK0ByS] at h

theorem extraK0_exists_cert (hs : Int) (hhs : hs ∈ allHsList) (m : Nat) (h : m ∈ extraK0ByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ c.fBits = [] ∧ checkExtraCert c = true := by
  unfold allHsList at hhs
  simp only [List.mem_append] at hhs
  rcases hhs with ((h0 | h1) | h2) | h3
  · exact extraK0_exists_cert_c0 hs h0 m h
  · exact extraK0_exists_cert_c1 hs h1 m h
  · exact extraK0_exists_cert_c2 hs h2 m h
  · exact extraK0_exists_cert_c3 hs h3 m h

private lemma extraKpos_exists_cert_c0 (hs : Int) (hhs : hs ∈ hsChunk0) (m : Nat) (h : m ∈ extraKposByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ checkExtraCert c = true := by
  fin_cases hhs
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((-73 : Int), m) ∈ ex_m73_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m73_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m73_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((-67 : Int), m) ∈ ex_m67_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m67_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m67_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((-63 : Int), m) ∈ ex_m63_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m63_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m63_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-60 : Int), m) ∈ ex_m60_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m60_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m60_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((-58 : Int), m) ∈ ex_m58_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m58_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m58_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((-55 : Int), m) ∈ ex_m55_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m55_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m55_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-52 : Int), m) ∈ ex_m52_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m52_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m52_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h

private lemma extraKpos_exists_cert_c1 (hs : Int) (hhs : hs ∈ hsChunk1) (m : Nat) (h : m ∈ extraKposByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ checkExtraCert c = true := by
  fin_cases hhs
  · simp [extraKposByS] at h
  · have hm : ((-45 : Int), m) ∈ ex_m45_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m45_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m45_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((-43 : Int), m) ∈ ex_m43_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m43_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m43_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-40 : Int), m) ∈ ex_m40_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m40_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m40_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((-39 : Int), m) ∈ ex_m39_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m39_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m39_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((-28 : Int), m) ∈ ex_m28_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m28_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m28_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-25 : Int), m) ∈ ex_m25_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m25_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m25_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-22 : Int), m) ∈ ex_m22_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m22_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m22_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((-13 : Int), m) ∈ ex_m13_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m13_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m13_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-10 : Int), m) ∈ ex_m10_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m10_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m10_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((-7 : Int), m) ∈ ex_m7_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m7_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m7_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((-1 : Int), m) ∈ ex_m1_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_m1_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_m1_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((5 : Int), m) ∈ ex_p5_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p5_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p5_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩

private lemma extraKpos_exists_cert_c2 (hs : Int) (hhs : hs ∈ hsChunk2) (m : Nat) (h : m ∈ extraKposByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ checkExtraCert c = true := by
  fin_cases hhs
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((9 : Int), m) ∈ ex_p9_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p9_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p9_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((14 : Int), m) ∈ ex_p14_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p14_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p14_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((18 : Int), m) ∈ ex_p18_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p18_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p18_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((20 : Int), m) ∈ ex_p20_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p20_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p20_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((27 : Int), m) ∈ ex_p27_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p27_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p27_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((30 : Int), m) ∈ ex_p30_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p30_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p30_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((35 : Int), m) ∈ ex_p35_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p35_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p35_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((36 : Int), m) ∈ ex_p36_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p36_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p36_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((38 : Int), m) ∈ ex_p38_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p38_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p38_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((47 : Int), m) ∈ ex_p47_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p47_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p47_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((50 : Int), m) ∈ ex_p50_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p50_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p50_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((53 : Int), m) ∈ ex_p53_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p53_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p53_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((56 : Int), m) ∈ ex_p56_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p56_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p56_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩

private lemma extraKpos_exists_cert_c3 (hs : Int) (hhs : hs ∈ hsChunk3) (m : Nat) (h : m ∈ extraKposByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ checkExtraCert c = true := by
  fin_cases hhs
  · have hm : ((57 : Int), m) ∈ ex_p57_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p57_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p57_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · have hm : ((62 : Int), m) ∈ ex_p62_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p62_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p62_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((63 : Int), m) ∈ ex_p63_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p63_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p63_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · have hm : ((75 : Int), m) ∈ ex_p75_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p75_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p75_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · have hm : ((77 : Int), m) ∈ ex_p77_kp.map (fun c => (c.hs, c.pMask)) := by
      rw [ex_p77_kp_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp ex_p77_kp_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h
  · simp [extraKposByS] at h

theorem extraKpos_exists_cert (hs : Int) (hhs : hs ∈ allHsList) (m : Nat) (h : m ∈ extraKposByS hs) :
    ∃ c : ExtraCert, c.hs = hs ∧ c.pMask = m ∧ checkExtraCert c = true := by
  unfold allHsList at hhs
  simp only [List.mem_append] at hhs
  rcases hhs with ((h0 | h1) | h2) | h3
  · exact extraKpos_exists_cert_c0 hs h0 m h
  · exact extraKpos_exists_cert_c1 hs h1 m h
  · exact extraKpos_exists_cert_c2 hs h2 m h
  · exact extraKpos_exists_cert_c3 hs h3 m h

private lemma loss_exists_cert_c0 (hs : Int) (hhs : hs ∈ hsChunk0) (m : Nat) (h : m ∈ lossByS hs) :
    ∃ c : LossCert, c.hs = hs ∧ c.pMask = m ∧ checkLossCert c = true := by
  fin_cases hhs
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-81 : Int), m) ∈ lo_m81.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m81_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m81_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · have hm : ((-78 : Int), m) ∈ lo_m78.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m78_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m78_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-72 : Int), m) ∈ lo_m72.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m72_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m72_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · have hm : ((-69 : Int), m) ∈ lo_m69.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m69_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m69_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-63 : Int), m) ∈ lo_m63.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m63_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m63_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-51 : Int), m) ∈ lo_m51.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m51_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m51_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · have hm : ((-48 : Int), m) ∈ lo_m48.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m48_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m48_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩

private lemma loss_exists_cert_c1 (hs : Int) (hhs : hs ∈ hsChunk1) (m : Nat) (h : m ∈ lossByS hs) :
    ∃ c : LossCert, c.hs = hs ∧ c.pMask = m ∧ checkLossCert c = true := by
  fin_cases hhs
  · simp [lossByS] at h
  · have hm : ((-45 : Int), m) ∈ lo_m45.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m45_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m45_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-36 : Int), m) ∈ lo_m36.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m36_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m36_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-27 : Int), m) ∈ lo_m27.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m27_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m27_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((-9 : Int), m) ∈ lo_m9.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m9_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m9_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · have hm : ((-6 : Int), m) ∈ lo_m6.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_m6_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_m6_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h

private lemma loss_exists_cert_c2 (hs : Int) (hhs : hs ∈ hsChunk2) (m : Nat) (h : m ∈ lossByS hs) :
    ∃ c : LossCert, c.hs = hs ∧ c.pMask = m ∧ checkLossCert c = true := by
  fin_cases hhs
  · have hm : ((6 : Int), m) ∈ lo_p6.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p6_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p6_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · have hm : ((9 : Int), m) ∈ lo_p9.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p9_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p9_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · have hm : ((12 : Int), m) ∈ lo_p12.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p12_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p12_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((21 : Int), m) ∈ lo_p21.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p21_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p21_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((27 : Int), m) ∈ lo_p27.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p27_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p27_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((42 : Int), m) ∈ lo_p42.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p42_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p42_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((51 : Int), m) ∈ lo_p51.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p51_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p51_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h

private lemma loss_exists_cert_c3 (hs : Int) (hhs : hs ∈ hsChunk3) (m : Nat) (h : m ∈ lossByS hs) :
    ∃ c : LossCert, c.hs = hs ∧ c.pMask = m ∧ checkLossCert c = true := by
  fin_cases hhs
  · have hm : ((57 : Int), m) ∈ lo_p57.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p57_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p57_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((63 : Int), m) ∈ lo_p63.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p63_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p63_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((72 : Int), m) ∈ lo_p72.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p72_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p72_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((81 : Int), m) ∈ lo_p81.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p81_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p81_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · have hm : ((87 : Int), m) ∈ lo_p87.map (fun c => (c.hs, c.pMask)) := by
      rw [lo_p87_map]; exact List.mem_map_of_mem h
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hm
    have hcOk := List.all_eq_true.mp lo_p87_ok c hcMem
    exact ⟨c, (Prod.mk.inj hcEq).1, (Prod.mk.inj hcEq).2, hcOk⟩
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h
  · simp [lossByS] at h

theorem loss_exists_cert (hs : Int) (hhs : hs ∈ allHsList) (m : Nat) (h : m ∈ lossByS hs) :
    ∃ c : LossCert, c.hs = hs ∧ c.pMask = m ∧ checkLossCert c = true := by
  unfold allHsList at hhs
  simp only [List.mem_append] at hhs
  rcases hhs with ((h0 | h1) | h2) | h3
  · exact loss_exists_cert_c0 hs h0 m h
  · exact loss_exists_cert_c1 hs h1 m h
  · exact loss_exists_cert_c2 hs h2 m h
  · exact loss_exists_cert_c3 hs h3 m h

private lemma checkForSCert_r0 (hs : Int) (hlo : -127 ≤ hs) (hhi : hs ≤ -64) :
    (hs ∈ allHsList ∧ ∃ sCerts, checkForSCert hs (inExtraK0 hs) (inExtra hs) (inLoss hs) sCerts = true) ∨
    (Nat.land (Nat.land maskU (shiftMask maskUA (-hs))) maskA == 0) = true := by
  have hmem : hs ∈ (List.range 64).map (fun i : Nat => (i : Int) + (-127)) := by
    rw [List.mem_map]
    have hlt : (hs - (-127 : Int)).toNat < 64 := by omega
    exact ⟨(hs - (-127 : Int)).toNat, List.mem_range.mpr hlt, by omega⟩
  fin_cases hmem
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m118, checkTree_m118⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m115, checkTree_m115⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m109, checkTree_m109⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m106, checkTree_m106⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m103, checkTree_m103⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m100, checkTree_m100⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m99, checkTree_m99⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m97, checkTree_m97⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m94, checkTree_m94⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m91, checkTree_m91⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m90, checkTree_m90⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m88, checkTree_m88⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m85, checkTree_m85⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m82, checkTree_m82⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m81, checkTree_m81⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m79, checkTree_m79⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m78, checkTree_m78⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m76, checkTree_m76⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m73, checkTree_m73⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m72, checkTree_m72⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m70, checkTree_m70⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m69, checkTree_m69⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m67, checkTree_m67⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m66, checkTree_m66⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m64, checkTree_m64⟩
    unfold allHsList; simp only [List.mem_append]; decide

private lemma checkForSCert_r1 (hs : Int) (hlo : -63 ≤ hs) (hhi : hs ≤ -1) :
    (hs ∈ allHsList ∧ ∃ sCerts, checkForSCert hs (inExtraK0 hs) (inExtra hs) (inLoss hs) sCerts = true) ∨
    (Nat.land (Nat.land maskU (shiftMask maskUA (-hs))) maskA == 0) = true := by
  have hmem : hs ∈ (List.range 63).map (fun i : Nat => (i : Int) + (-63)) := by
    rw [List.mem_map]
    have hlt : (hs - (-63 : Int)).toNat < 63 := by omega
    exact ⟨(hs - (-63 : Int)).toNat, List.mem_range.mpr hlt, by omega⟩
  fin_cases hmem
  · left; refine ⟨?_, treeCert_m63, checkTree_m63⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m61, checkTree_m61⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m60, checkTree_m60⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m58, checkTree_m58⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_m55, checkTree_m55⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m54, checkTree_m54⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m52, checkTree_m52⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m51, checkTree_m51⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m49, checkTree_m49⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m48, checkTree_m48⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m46, checkTree_m46⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m45, checkTree_m45⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m43, checkTree_m43⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m42, checkTree_m42⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m40, checkTree_m40⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m39, checkTree_m39⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m37, checkTree_m37⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m36, checkTree_m36⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m34, checkTree_m34⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m33, checkTree_m33⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m31, checkTree_m31⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m30, checkTree_m30⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m28, checkTree_m28⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m27, checkTree_m27⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m25, checkTree_m25⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m24, checkTree_m24⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m22, checkTree_m22⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m21, checkTree_m21⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m19, checkTree_m19⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m18, checkTree_m18⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m16, checkTree_m16⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m15, checkTree_m15⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m13, checkTree_m13⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m12, checkTree_m12⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m10, checkTree_m10⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m9, checkTree_m9⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m7, checkTree_m7⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m6, checkTree_m6⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m4, checkTree_m4⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_m3, checkTree_m3⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_m1, checkTree_m1⟩
    unfold allHsList; simp only [List.mem_append]; decide

private lemma checkForSCert_r2 (hs : Int) (hlo : 1 ≤ hs) (hhi : hs ≤ 63) :
    (hs ∈ allHsList ∧ ∃ sCerts, checkForSCert hs (inExtraK0 hs) (inExtra hs) (inLoss hs) sCerts = true) ∨
    (Nat.land (Nat.land maskU (shiftMask maskUA (-hs))) maskA == 0) = true := by
  have hmem : hs ∈ (List.range 63).map (fun i : Nat => (i : Int) + (1)) := by
    rw [List.mem_map]
    have hlt : (hs - (1 : Int)).toNat < 63 := by omega
    exact ⟨(hs - (1 : Int)).toNat, List.mem_range.mpr hlt, by omega⟩
  fin_cases hmem
  · right; rfl
  · left; refine ⟨?_, treeCert_p2, checkTree_p2⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p3, checkTree_p3⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p5, checkTree_p5⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p6, checkTree_p6⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p8, checkTree_p8⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p9, checkTree_p9⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p11, checkTree_p11⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p12, checkTree_p12⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p14, checkTree_p14⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p15, checkTree_p15⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p17, checkTree_p17⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p18, checkTree_p18⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p20, checkTree_p20⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p21, checkTree_p21⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p23, checkTree_p23⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p24, checkTree_p24⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p26, checkTree_p26⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p27, checkTree_p27⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p29, checkTree_p29⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p30, checkTree_p30⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p32, checkTree_p32⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p33, checkTree_p33⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p35, checkTree_p35⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p36, checkTree_p36⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p38, checkTree_p38⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p39, checkTree_p39⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p41, checkTree_p41⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p42, checkTree_p42⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p44, checkTree_p44⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p45, checkTree_p45⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p47, checkTree_p47⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p48, checkTree_p48⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p50, checkTree_p50⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p51, checkTree_p51⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p53, checkTree_p53⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p54, checkTree_p54⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p56, checkTree_p56⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p57, checkTree_p57⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p59, checkTree_p59⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_p62, checkTree_p62⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p63, checkTree_p63⟩
    unfold allHsList; simp only [List.mem_append]; decide

private lemma checkForSCert_r3 (hs : Int) (hlo : 64 ≤ hs) (hhi : hs ≤ 127) :
    (hs ∈ allHsList ∧ ∃ sCerts, checkForSCert hs (inExtraK0 hs) (inExtra hs) (inLoss hs) sCerts = true) ∨
    (Nat.land (Nat.land maskU (shiftMask maskUA (-hs))) maskA == 0) = true := by
  have hmem : hs ∈ (List.range 64).map (fun i : Nat => (i : Int) + (64)) := by
    rw [List.mem_map]
    have hlt : (hs - (64 : Int)).toNat < 64 := by omega
    exact ⟨(hs - (64 : Int)).toNat, List.mem_range.mpr hlt, by omega⟩
  fin_cases hmem
  · right; rfl
  · left; refine ⟨?_, treeCert_p65, checkTree_p65⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p66, checkTree_p66⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p68, checkTree_p68⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_p71, checkTree_p71⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p72, checkTree_p72⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p74, checkTree_p74⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p75, checkTree_p75⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p77, checkTree_p77⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p78, checkTree_p78⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p80, checkTree_p80⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p81, checkTree_p81⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p83, checkTree_p83⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_p86, checkTree_p86⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p87, checkTree_p87⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_p90, checkTree_p90⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p92, checkTree_p92⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p93, checkTree_p93⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p95, checkTree_p95⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p96, checkTree_p96⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p98, checkTree_p98⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_p101, checkTree_p101⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p102, checkTree_p102⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p104, checkTree_p104⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p105, checkTree_p105⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p107, checkTree_p107⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p108, checkTree_p108⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p110, checkTree_p110⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · left; refine ⟨?_, treeCert_p116, checkTree_p116⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · left; refine ⟨?_, treeCert_p117, checkTree_p117⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · left; refine ⟨?_, treeCert_p119, checkTree_p119⟩
    unfold allHsList; simp only [List.mem_append]; decide
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl
  · right; rfl

theorem checkForSCert_all (hs : Int) (hlo : -127 ≤ hs) (hhi : hs ≤ 127) (hne : hs ≠ 0) :
    (hs ∈ allHsList ∧ ∃ sCerts, checkForSCert hs (inExtraK0 hs) (inExtra hs) (inLoss hs) sCerts = true) ∨
    (Nat.land (Nat.land maskU (shiftMask maskUA (-hs))) maskA == 0) = true := by
  by_cases h1 : hs ≤ -64
  · exact checkForSCert_r0 hs hlo h1
  · by_cases h2 : hs ≤ -1
    · exact checkForSCert_r1 hs (by omega) h2
    · by_cases h3 : hs ≤ 63
      · exact checkForSCert_r2 hs (by omega) h3
      · exact checkForSCert_r3 hs (by omega) hhi

end Gk04
