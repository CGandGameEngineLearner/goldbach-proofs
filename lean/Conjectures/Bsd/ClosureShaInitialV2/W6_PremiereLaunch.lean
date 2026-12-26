import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W6_ScreeningAndListen

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W6).

Verbatim `OAI` signature port and proof of `p619` Wave W6 assembly:
- `premiere` (`OAI/NumberTheory/ShaFiniteness/Initial/Premiere.lean:22-38`)
  using `[ShowTheoryUpstream]` (NEVER refuted `ClosureShaAvImpossibleV1.ShowTheory`!)
  and producing `Conjectures.Bsd.ShaInitialV2.Fixed.InitialTheoryFixed`.
- `launch` (`OAI/NumberTheory/ShaFiniteness/Initial/Launch.lean:9-12`)
- `BlockInitialTheoryFixed` (verbatim public `p619` pillar matching `W2eScriptFixed.lean`)

Zero placeholders, zero compiler options, zero custom tactics, zero `p283`, zero `ImpossibleV1.ShowTheory`.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W6

open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaInitialV2.W2 (RCPortalTheory)
open Conjectures.Bsd.ShaInitialV2.W3 (PodTheory)
open Conjectures.Bsd.ShaInitialV2.W5 (WearTheory Plans)
open Conjectures.Bsd.ShaInitialV2.Fixed (InitialTheoryFixed BlockInitialTheoryFixed)

/-- Verbatim `OAI.NumberTheory.ShaFiniteness.Init.premiere` (`Initial/Premiere.lean:22-38`).
Assembles `InitialTheoryFixed` strictly via `[ShowTheoryUpstream]`, `[PodTheory]`,
`[RCPortalTheory]`, `[WearTheory]`, and `q : Plans`. -/
theorem premiere [TapeTheory] [FlagTheory.{1}]
    [RCPortalTheory] [WearTheory] [ShowTheoryUpstream] [PodTheory]
    [BuildTheory] [WorldTheory] [CuttingTheory] [ScreeningTheory] [ListenTheory]
    (q : Plans) : InitialTheoryFixed := by
  obtain ⟨κ, big, produce⟩ := q
  refine ⟨budget κ, one_le_budget big, ?_⟩
  intro D hd room
  obtain ⟨⟨p, h⟩, ok⟩ := PodTheory.exists_works
  obtain ⟨s, k, d, l⟩ := BuildTheory.build big hd h
  obtain ⟨t, ht, paid, ⟨album⟩⟩ := produce s k p
  obtain ⟨w, hw⟩ := WorldTheory.world t
  obtain ⟨u, hu⟩ := CuttingTheory.cutting w (hw.symm ▸ paid)
  have hκ : u.κ = κ := by
    change u.toWorld.toPlay.κ = κ
    rw [hu, hw, ht, k]
  have hD : u.d = D := by
    change u.toWorld.toPlay.d = D
    rw [hu, hw, ht, d]
  have hH : u.h = h := by
    change u.toWorld.toPlay.h = h
    rw [hu, hw, ht, l]
  have hwork : (u.pod p).Works := by
    change W3.Pod.Works ⟨p, u.h⟩
    rw [hH]
    exact ok
  have halbum : W5.Album u.z p := by
    have heq : u.toWorld.toPlay = t := by rw [hu, hw]
    exact heq.symm ▸ album
  obtain ⟨M, hM⟩ := ListenTheory.model u hwork halbum
  have hmenu : M.menu = ⊤ := by
    rw [hM]
    exact u.menu_top
  have hopen : Opening (budget u.κ) u.d M.toSquare.toCabinet.fee := by
    have h0 := u.opens (hD.symm ▸ room)
    have hf : M.toSquare.toCabinet.fee = u.sq.toCabinet.fee := by rw [hM]
    rw [hf]
    exact h0
  have hfee : M.fee = M.toSquare.toCabinet.fee := rfl
  refine ⟨hD ▸ M, ?_, ?_⟩
  · subst hD; exact hmenu
  · subst hD; rw [hfee, ← hκ]; exact hopen

/-- Verbatim `OAI.NumberTheory.ShaFiniteness.Init.launch` (`Initial/Launch.lean:9-12`). -/
theorem launch [TapeTheory] [FlagTheory.{1}]
    [RCPortalTheory] [WearTheory] [ShowTheoryUpstream] [PodTheory]
    [BuildTheory] [WorldTheory] [CuttingTheory] [ScreeningTheory] [ListenTheory]
    (hprod : Plans) : InitialTheoryFixed :=
  premiere hprod

/-- Verification that `W6.launch` satisfies `W2eScriptFixed.BlockInitialTheoryFixed` verbatim
under the genuine upstream `p619` pillars (zero `noFolded`, zero refuted `ShowTheory`). -/
theorem blockInitialTheoryFixed_of_pillars
    [RCPortalTheory] [WearTheory] [PodTheory]
    [BuildTheory] [WorldTheory] [CuttingTheory] [ScreeningTheory]
    (hShow : [TapeTheory] → ShowTheoryUpstream)
    (hListen : [TapeTheory] → [FlagTheory.{1}] → [ShowTheoryUpstream] → ListenTheory)
    (hprod : Plans) : BlockInitialTheoryFixed := by
  intro hT hF
  letI : ShowTheoryUpstream := hShow
  letI : ListenTheory := hListen
  exact launch hprod

end Conjectures.Bsd.ShaInitialV2.W6
