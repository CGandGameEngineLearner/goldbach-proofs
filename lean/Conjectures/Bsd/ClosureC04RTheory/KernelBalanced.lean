import Mathlib
import Conjectures.Bsd.ClosureC04RTheory.Compat
/-! Task L-bsd-closure-p15-r-kernel-balanced.
The pointwise kernel is a cut by an element chase with IsHom.comm and RFLaws.valid.
Saturation and tape neutrality come from Coh.bundle_iff, Coh.exists_torsion, Coh.tor_pos and the
charge rules; the rank law comes from IsTape.two (additivity on the tape), SharpRF.sharp
(generic isomorphisms along a slot) and Conjectures.Bsd.C04RTheoryCompat.maxEval_of WeakRF (evaluation at the mass of a box). -/

namespace Conjectures.Bsd.C04RTheoryKB

open Conjectures.Bsd.SeedC03 in
theorem memMap {C : Sheet} (f : C.Arr) (U : C.Cut) (y : C.El) :
    y ∈ f.map U ↔ ∃ x, x ∈ U ∧ f.run x = y := by
  change y ∈ AddSubgroup.map f.run U.sg ↔ ∃ x, x ∈ U.sg ∧ f.run x = y
  exact AddSubgroup.mem_map

open Conjectures.Bsd.SeedC03 in
theorem memComap {C : Sheet} (f : C.Arr) (U : C.Cut) (x : C.El) :
    x ∈ f.comap U ↔ x ∈ C.fiber f.src ∧ f.run x ∈ U := by
  change x ∈ C.fiber f.src ⊓ AddSubgroup.comap f.run U.sg ↔ x ∈ C.fiber f.src ∧ f.run x ∈ U.sg
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap]

open Conjectures.Bsd.SeedC03 in
theorem memBot {C : Sheet} (x : C.El) : x ∈ (⊥ : C.Cut) ↔ x = 0 := by
  change x ∈ (⊥ : AddSubgroup C.El) ↔ x = 0
  exact AddSubgroup.mem_bot

open Conjectures.Bsd.SeedC03 in
theorem memKer {C : Sheet} (f : C.Arr) (x : C.El) :
    x ∈ f.ker ↔ x ∈ C.fiber f.src ∧ f.run x = 0 := by
  change x ∈ f.comap ⊥ ↔ x ∈ C.fiber f.src ∧ f.run x = 0
  rw [memComap, memBot]

open Conjectures.Bsd.SeedC03 in
theorem memInf {C : Sheet} (U V : C.Cut) (x : C.El) : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := by
  change x ∈ U.sg ⊓ V.sg ↔ x ∈ U.sg ∧ x ∈ V.sg
  exact AddSubgroup.mem_inf

open Conjectures.Bsd.SeedC03 in
theorem memSup {C : Sheet} (U V : C.Cut) (x : C.El) :
    x ∈ U ⊔ V ↔ ∃ u, u ∈ U ∧ ∃ v, v ∈ V ∧ u + v = x := by
  change x ∈ U.sg ⊔ V.sg ↔ ∃ u, u ∈ U.sg ∧ ∃ v, v ∈ V.sg ∧ u + v = x
  exact AddSubgroup.mem_sup

open Conjectures.Bsd.SeedC03 in
theorem runMem {C : Sheet} (f : C.Arr) (x : C.El) : f.run x ∈ C.fiber f.tgt :=
  C.tgt_rule f.good x

open Conjectures.Bsd.SeedC03 in
theorem mapLeFull {C : Sheet} (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := (memMap f U y).mp hy
  exact runMem f x

open Conjectures.Bsd.SeedC03 in
theorem comapLeFull {C : Sheet} (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full := by
  intro x hx
  exact ((memComap f U x).mp hx).1

open Conjectures.Bsd.SeedC03 in
theorem kerLeFull {C : Sheet} (f : C.Arr) : f.ker ≤ f.src.full := by
  intro x hx
  exact ((memKer f x).mp hx).1

open Conjectures.Bsd.SeedC03 in
theorem mapMono {C : Sheet} (f : C.Arr) {U V : C.Cut} (h : U ≤ V) : f.map U ≤ f.map V := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (memMap f U y).mp hy
  exact (memMap f V _).mpr ⟨x, h hx, rfl⟩

open Conjectures.Bsd.SeedC03 in
theorem comapMono {C : Sheet} (f : C.Arr) {U V : C.Cut} (h : U ≤ V) :
    f.comap U ≤ f.comap V := by
  intro x hx
  obtain ⟨h1, h2⟩ := (memComap f U x).mp hx
  exact (memComap f V x).mpr ⟨h1, h h2⟩

open Conjectures.Bsd.SeedC03 in
theorem mapKer {C : Sheet} (f : C.Arr) : f.map f.ker = ⊥ := by
  apply le_antisymm
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (memMap f f.ker y).mp hy
    exact (memBot _).mpr ((memKer f x).mp hx).2
  · exact bot_le

open Conjectures.Bsd.SeedC03 in
theorem leKerOfMap {C : Sheet} (f : C.Arr) {V : C.Cut} (hV : V ≤ f.src.full)
    (h : f.map V = ⊥) : V ≤ f.ker := by
  intro x hx
  refine (memKer f x).mpr ⟨hV hx, ?_⟩
  have h1 : f.run x ∈ f.map V := (memMap f V _).mpr ⟨x, hx, rfl⟩
  rw [h] at h1
  exact (memBot _).mp h1

open Conjectures.Bsd.SeedC03 in
theorem epiSurj {C : Sheet} {f : C.Arr} (hf : f.Epi) {y : C.El} (hy : y ∈ C.fiber f.tgt) :
    ∃ x, x ∈ C.fiber f.src ∧ f.run x = y := by
  have hf' : f.im = f.tgt.full := hf
  have h1 : y ∈ f.im := by
    rw [hf']
    exact hy
  exact (memMap f f.src.full y).mp h1

open Conjectures.Bsd.SeedC03 in
theorem monoInj {C : Sheet} {f : C.Arr} (hf : f.Mono) {x : C.El} (hx : x ∈ C.fiber f.src)
    (h : f.run x = 0) : x = 0 := by
  have hf' : f.ker = ⊥ := hf
  have h1 : x ∈ f.ker := (memKer f x).mpr ⟨hx, h⟩
  rw [hf'] at h1
  exact (memBot x).mp h1

open Conjectures.Bsd.SeedC03 in
theorem eqBotOfComapLeKer {C : Sheet} {f : C.Arr} (hf : f.Epi) {U : C.Cut}
    (hU : U ≤ f.tgt.full) (h : f.comap U ≤ f.ker) : U = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  obtain ⟨x, hx, rfl⟩ := epiSurj hf (hU hy)
  have h1 : x ∈ f.comap U := (memComap f U x).mpr ⟨hx, hy⟩
  exact (memBot _).mpr ((memKer f x).mp (h h1)).2

open Conjectures.Bsd.SeedC03 in
theorem chargeMapMono {C : Sheet} (q : C.Charge) {f : C.Arr} (hf : f.Mono) {U : C.Cut}
    (hU : U ≤ f.src.full) : q.eval (f.map U) = q.eval U := by
  have hf' : f.ker = ⊥ := hf
  have h := q.map f hU
  have h2 : U ⊓ (⊥ : C.Cut) = ⊥ := le_bot_iff.mp inf_le_right
  rw [hf', h2, q.zero, add_zero] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem chargeKerAdd {C : Sheet} (q : C.Charge) (f : C.Arr) :
    q.eval f.im + q.eval f.ker = q.eval f.src.full := by
  have h := q.map f (le_refl f.src.full)
  have h2 : f.src.full ⊓ f.ker = f.ker := inf_eq_right.mpr (kerLeFull f)
  rw [h2] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem lenNonneg {C : Sheet} [C.Length] (U : C.Cut) :
    0 ≤ (Sheet.Length.charge C).eval U := by
  have h := Sheet.Length.mono (C := C) (bot_le (a := U))
  have h2 : (Sheet.Length.charge C).eval ⊥ = 0 := (Sheet.Length.charge C).zero
  exact h2 ▸ h

open Conjectures.Bsd.SeedC03 in
theorem inclTgt {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).tgt = X :=
  Sheet.Reg.incl_tgt X _ _

open Conjectures.Bsd.SeedC03 in
theorem inclMono {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).Mono :=
  Sheet.Reg.incl_mono X _ _

open Conjectures.Bsd.SeedC03 in
theorem inclIm {C : Sheet} [C.Reg] (X : C.Ob) (U : C.Cut) : (X.incl U).im = U ⊓ X.full :=
  Sheet.Reg.incl_im X _ _

open Conjectures.Bsd.SeedC03 in
theorem projSrc {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).src = X :=
  Sheet.Coker.proj_src X _ _

open Conjectures.Bsd.SeedC03 in
theorem projEpi {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) : (X.proj U).Epi :=
  Sheet.Coker.proj_epi X _ _

open Conjectures.Bsd.SeedC03 in
theorem projKer {C : Sheet} [C.Coker] (X : C.Ob) (U : C.Cut) :
    (X.proj U).ker = U ⊓ X.full :=
  Sheet.Coker.proj_ker X _ _

open Conjectures.Bsd.SeedC03 in
theorem cutMono {C D : Sheet} (F : C.Map D) [F.PP] {U V : C.Cut} (h : U ≤ V) :
    F.cut U ≤ F.cut V := by
  have h1 : U ⊔ V = V := sup_eq_right.mpr h
  have h2 := Conjectures.Bsd.C04RTheoryCompat.cut_sup F U V
  rw [h1] at h2
  rw [h2]
  exact le_sup_left

open Conjectures.Bsd.SeedC03 in
theorem cutKer {C D : Sheet} (F : C.Map D) [F.PP] [F.Total] (f : C.Arr) :
    F.cut f.ker = (F.arr f).ker := by
  have h := Conjectures.Bsd.C04RTheoryCompat.cut_comap F f ⊥ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) bot_le
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_bot F] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem arrMono {C D : Sheet} (F : C.Map D) [F.PP] [F.Total] {f : C.Arr} (hf : f.Mono) :
    (F.arr f).Mono := by
  have h : f.ker = ⊥ := hf
  have h2 := cutKer F f
  rw [h, Conjectures.Bsd.C04RTheoryCompat.cut_bot F] at h2
  exact h2.symm

open Conjectures.Bsd.SeedC03 in
theorem cutMapEqBot {C D : Sheet} (F : C.Map D) [F.PP] [F.Total] (f : C.Arr) {V : C.Cut}
    (hV : V ≤ f.src.full) (h : F.cut V ≤ F.cut f.ker) : F.cut (f.map V) = ⊥ := by
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_map F f V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hV]
  apply le_bot_iff.mp
  rw [cutKer F f] at h
  have h2 := mapMono (F.arr f) h
  rw [mapKer] at h2
  exact h2

open Conjectures.Bsd.SeedC03 in
theorem cutComapOfBot {C D : Sheet} (F : C.Map D) [F.PP] [F.Total] (f : C.Arr) {U : C.Cut}
    (hU : U ≤ f.tgt.full) (h : F.cut U = ⊥) : F.cut (f.comap U) = F.cut f.ker := by
  rw [Conjectures.Bsd.C04RTheoryCompat.cut_comap F f U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hU, h]
  exact (cutKer F f).symm

open Conjectures.Bsd.SeedC03 in
theorem leKerOfCut (W : Coh) (f : W.C.Arr) (hB : W.Bundle f.tgt) {V : W.C.Cut}
    (hV : V ≤ f.src.full) (h : W.η.cut V ≤ W.η.cut f.ker) : V ≤ f.ker := by
  apply leKerOfMap f hV
  exact (W.bundle_iff f.tgt).mp hB (mapLeFull f V) (cutMapEqBot W.η f hV h)

open Conjectures.Bsd.SeedC03 in
theorem leOfSaturated (W : Coh) {A : W.C.Ob} {U V : W.C.Cut} (hU : W.Saturated A U)
    (hV : V ≤ A.full) (h : W.η.cut V ≤ W.η.cut U) : V ≤ U := by
  have hk : (A.proj U).ker = U := by
    rw [projKer]
    exact inf_eq_left.mpr hU.le
  have hV' : V ≤ (A.proj U).src.full := by
    rw [projSrc]
    exact hV
  have h' : W.η.cut V ≤ W.η.cut (A.proj U).ker := by
    rw [hk]
    exact h
  have h3 := leKerOfCut W (A.proj U) hU.bundle hV' h'
  rw [hk] at h3
  exact h3

open Conjectures.Bsd.SeedC03 in
theorem saturatedKer (W : Coh) (f : W.C.Arr) (hB : W.Bundle f.tgt) :
    W.Saturated f.src f.ker := by
  refine ⟨kerLeFull f, ?_⟩
  refine (W.bundle_iff _).mpr ?_
  intro U hU hc
  have hk : (f.src.proj f.ker).ker = f.ker := by
    rw [projKer]
    exact inf_eq_left.mpr (kerLeFull f)
  apply eqBotOfComapLeKer (projEpi f.src f.ker) hU
  rw [hk]
  apply leKerOfCut W f hB
  · have h1 := comapLeFull (f.src.proj f.ker) U
    rw [projSrc] at h1
    exact h1
  · exact le_of_eq (by rw [cutComapOfBot W.η (f.src.proj f.ker) hU hc, hk])

open Conjectures.Bsd.SeedC03 in
theorem existsSaturated (W : Coh) (A : W.C.Ob) {V : W.C.Cut} (hV : V ≤ A.full) :
    ∃ U, W.Saturated A U ∧ W.η.cut U = W.η.cut V := by
  obtain ⟨T, hT, hcT, hbT⟩ := W.exists_torsion (A.quot V)
  have hπs : (A.proj V).src = A := projSrc A V
  have hπk : (A.proj V).ker = V := by
    rw [projKer]
    exact inf_eq_left.mpr hV
  have hρk : ((A.quot V).proj T).ker = T := by
    rw [projKer]
    exact inf_eq_left.mpr hT
  have hUle : (A.proj V).comap T ≤ A.full := by
    have h1 := comapLeFull (A.proj V) T
    rw [hπs] at h1
    exact h1
  have hcU : W.η.cut ((A.proj V).comap T) = W.η.cut V := by
    rw [cutComapOfBot W.η (A.proj V) hT hcT, hπk]
  refine ⟨(A.proj V).comap T, ⟨hUle, ?_⟩, hcU⟩
  refine (W.bundle_iff _).mpr ?_
  intro U' hU' hcU'
  have hπ's : (A.proj ((A.proj V).comap T)).src = A := projSrc _ _
  have hπ'k : (A.proj ((A.proj V).comap T)).ker = (A.proj V).comap T := by
    rw [projKer]
    exact inf_eq_left.mpr hUle
  apply eqBotOfComapLeKer (projEpi A ((A.proj V).comap T)) hU'
  rw [hπ'k]
  have hV'A : (A.proj ((A.proj V).comap T)).comap U' ≤ A.full := by
    have h1 := comapLeFull (A.proj ((A.proj V).comap T)) U'
    rw [hπ's] at h1
    exact h1
  have hcV' : W.η.cut ((A.proj ((A.proj V).comap T)).comap U') = W.η.cut (A.proj V).ker := by
    rw [cutComapOfBot W.η _ hU' hcU', hπ'k, hcU, hπk]
  have hV'src : (A.proj ((A.proj V).comap T)).comap U' ≤ (A.proj V).src.full := by
    rw [hπs]
    exact hV'A
  have hcmap : W.η.cut ((A.proj V).map ((A.proj ((A.proj V).comap T)).comap U')) = ⊥ :=
    cutMapEqBot W.η (A.proj V) hV'src (le_of_eq hcV')
  have hmapsrc : (A.proj V).map ((A.proj ((A.proj V).comap T)).comap U') ≤
      ((A.quot V).proj T).src.full := by
    rw [projSrc (A.quot V) T]
    exact mapLeFull (A.proj V) _
  have hle := leKerOfCut W ((A.quot V).proj T) hbT hmapsrc (by rw [hcmap]; exact bot_le)
  rw [hρk] at hle
  intro x hx
  refine (memComap (A.proj V) T x).mpr ⟨hV'src hx, ?_⟩
  exact hle ((memMap _ _ _).mpr ⟨x, hx, rfl⟩)

open Conjectures.Bsd.SeedC03 in
theorem chargeLeAux (W : Coh) (j π : W.C.Arr) (hj : j.Mono) (hπ : π.Epi) (hs : π.src = j.src)
    {V : W.C.Cut} (hk : π.ker = j.comap V) (hV : V ≤ j.im)
    (h : W.η.cut j.im ≤ W.η.cut V) : W.charge.eval V ≤ W.charge.eval j.im := by
  have hd := fun X => (Sheet.Map.Total.all X : W.η.Dom X)
  have e1 : W.charge.eval j.im = W.charge.eval j.src.full :=
    chargeMapMono W.charge hj (le_refl j.src.full)
  have hmapV : j.map (j.comap V) = V := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (memMap j _ y).mp hy
      exact ((memComap j V x).mp hx).2
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (memMap j j.src.full y).mp (hV hy)
      exact (memMap j _ _).mpr ⟨x, (memComap j V x).mpr ⟨hx, hy⟩, rfl⟩
  have e2 : W.charge.eval V = W.charge.eval (j.comap V) := by
    have h2 := chargeMapMono W.charge hj (comapLeFull j V)
    rw [hmapV] at h2
    exact h2
  have e3 := chargeKerAdd W.charge π
  have hπ' : π.im = π.tgt.full := hπ
  rw [hπ', hk, hs] at e3
  have e4 : 0 ≤ W.charge.eval π.tgt.full := by
    by_cases hb : π.tgt.full = ⊥
    · exact le_of_eq (by rw [hb, W.charge.zero])
    · have hfull : j.src.full = j.comap j.im := by
        apply le_antisymm
        · intro x hx
          exact (memComap j j.im x).mpr ⟨hx, (memMap j j.src.full _).mpr ⟨x, hx, rfl⟩⟩
        · exact comapLeFull j j.im
      have hVt : V ≤ j.tgt.full := by
        intro x hx
        exact mapLeFull j j.src.full (hV hx)
      have hcut : W.η.cut π.src.full ≤ W.η.cut π.ker := by
        rw [hs, hk, hfull, Conjectures.Bsd.C04RTheoryCompat.cut_comap W.η j j.im (hd _) (hd _) (mapLeFull j _),
          Conjectures.Bsd.C04RTheoryCompat.cut_comap W.η j V (hd _) (hd _) hVt]
        exact comapMono _ h
      have hbot : W.η.cut (π.map π.src.full) = ⊥ := cutMapEqBot W.η π (le_refl _) hcut
      have hfullG : (W.η.ob π.tgt).full = ⊥ := by
        rw [← Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (hd π.tgt), ← hπ']
        exact hbot
      have htor : W.Tor π.tgt := by
        show (Sheet.Length.charge W.G).eval (W.η.ob π.tgt).full = 0
        rw [hfullG]
        exact (Sheet.Length.charge W.G).zero
      exact (W.tor_pos htor hb).le
  linarith

open Conjectures.Bsd.SeedC03 in
theorem chargeLeOfCut (W : Coh) {A : W.C.Ob} {U V : W.C.Cut} (hVU : V ≤ U) (hU : U ≤ A.full)
    (h : W.η.cut U ≤ W.η.cut V) : W.charge.eval V ≤ W.charge.eval U := by
  have hji : (A.incl U).im = U := by
    rw [inclIm]
    exact inf_eq_left.mpr hU
  have hk : ((A.incl U).src.proj ((A.incl U).comap V)).ker = (A.incl U).comap V := by
    rw [projKer]
    exact inf_eq_left.mpr (comapLeFull _ _)
  have key := chargeLeAux W (A.incl U) ((A.incl U).src.proj ((A.incl U).comap V))
    (inclMono A U) (projEpi _ _) (projSrc _ _) hk (by rw [hji]; exact hVU)
    (by rw [hji]; exact h)
  rw [hji] at key
  exact key

open Conjectures.Bsd.SeedC03 in
theorem chargeNonpos (W : Coh) {A : W.C.Ob} (hA : W.Neutral A) {V : W.C.Cut}
    (hV : V ≤ A.full) : W.charge.eval V ≤ 0 := by
  obtain ⟨U, hsat, hcut⟩ := existsSaturated W A hV
  have hex : ∃ U, W.Saturated A U ∧ W.η.cut U = W.η.cut V := ⟨U, hsat, hcut⟩
  have hspec : W.Saturated A (W.sat A (W.η.cut V)) ∧
      W.η.cut (W.sat A (W.η.cut V)) = W.η.cut V := Classical.epsilon_spec hex
  have hreg : W.Reg A (W.η.cut V) :=
    { bundle := hA.bundle
      le := Conjectures.Bsd.C04RTheoryCompat.cut_le_full W.η (Sheet.Map.Total.all _) hV
      lift := ⟨V, hV, rfl⟩ }
  have hdeg : W.deg A (W.η.cut V) ≤ 0 := hA.le hreg
  have hle : V ≤ W.sat A (W.η.cut V) :=
    leOfSaturated W hspec.1 hV (le_of_eq hspec.2.symm)
  have hch := chargeLeOfCut W hle hspec.1.le (le_of_eq hspec.2)
  exact hch.trans hdeg

open Conjectures.Bsd.SeedC03 in
theorem neutralKer (W : Coh) (f : W.C.Arr) (hA : W.Neutral f.src) (hB : W.Neutral f.tgt) :
    W.Neutral (f.src.sub f.ker) := by
  have hjt : (f.src.incl f.ker).tgt = f.src := inclTgt _ _
  have hjm : (f.src.incl f.ker).Mono := inclMono _ _
  have hji : (f.src.incl f.ker).im = f.ker := by
    rw [inclIm]
    exact inf_eq_left.mpr (kerLeFull f)
  have hAj : W.Neutral (f.src.incl f.ker).tgt := by
    rw [hjt]
    exact hA
  refine Coh.neutral_iff.mpr ⟨?_, ?_, ?_⟩
  · refine (W.bundle_iff _).mpr ?_
    intro U hU hc
    have h1 := leKerOfCut W (f.src.incl f.ker) hAj.bundle hU (by rw [hc]; exact bot_le)
    have hjk : (f.src.incl f.ker).ker = ⊥ := hjm
    rw [hjk] at h1
    exact le_bot_iff.mp h1
  · have e1 : W.charge.eval (f.src.incl f.ker).im =
        W.charge.eval (f.src.incl f.ker).src.full :=
      chargeMapMono W.charge hjm (le_refl (f.src.incl f.ker).src.full)
    rw [hji] at e1
    have e2 := chargeKerAdd W.charge f
    have e3 : W.charge.eval f.src.full = 0 := hA.eq
    have e4 : W.charge.eval f.ker ≤ 0 := chargeNonpos W hA (kerLeFull f)
    have e5 : W.charge.eval f.im ≤ 0 := chargeNonpos W hB (mapLeFull f _)
    show W.charge.eval (f.src.incl f.ker).src.full = 0
    linarith
  · intro X hX
    obtain ⟨U1, hU1, hc1⟩ := hX.lift
    obtain ⟨U, hsat, hcut⟩ := existsSaturated W (f.src.sub f.ker) hU1
    have hex : ∃ U, W.Saturated (f.src.sub f.ker) U ∧ W.η.cut U = X :=
      ⟨U, hsat, hcut.trans hc1⟩
    have hspec : W.Saturated (f.src.sub f.ker) (W.sat (f.src.sub f.ker) X) ∧
        W.η.cut (W.sat (f.src.sub f.ker) X) = X := Classical.epsilon_spec hex
    have hle : W.sat (f.src.sub f.ker) X ≤ (f.src.incl f.ker).src.full := hspec.1.le
    have e1 := chargeMapMono W.charge hjm hle
    have e2 := chargeNonpos W hAj (mapLeFull (f.src.incl f.ker) (W.sat (f.src.sub f.ker) X))
    show W.charge.eval (W.sat (f.src.sub f.ker) X) ≤ 0
    linarith

open Conjectures.Bsd.SeedC03 in
theorem rankSub (W : Coh) (A : W.C.Ob) {K : W.C.Cut} (hK : K ≤ A.full) :
    W.r (A.sub K) = (Sheet.Length.charge W.G).eval (W.η.cut K) := by
  have hd := fun X => (Sheet.Map.Total.all X : W.η.Dom X)
  have hji : (A.incl K).im = K := by
    rw [inclIm]
    exact inf_eq_left.mpr hK
  have hηm : (W.η.arr (A.incl K)).Mono := arrMono W.η (inclMono A K)
  have h1 : W.η.cut K = (W.η.arr (A.incl K)).map (W.η.cut (A.incl K).src.full) := by
    rw [← Conjectures.Bsd.C04RTheoryCompat.cut_map W.η (A.incl K) _ (hd _) (hd _) (le_refl _)]
    exact congrArg W.η.cut hji.symm
  have h2 : W.η.cut (A.incl K).src.full ≤ (W.η.arr (A.incl K)).src.full :=
    le_of_eq (by rw [W.η.src_arr, Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (hd _)])
  have h3 := chargeMapMono (Sheet.Length.charge W.G) hηm h2
  rw [h1, h3, Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (hd _)]
  rfl

open Conjectures.Bsd.SeedC03 in
theorem chargeKerSquare {C : Sheet} (q : C.Charge) {a b g g' : C.Arr}
    (hsq : ∀ x, g'.run (a.run x) = b.run (g.run x))
    (h1 : a.src = g.src) (h2 : a.tgt = g'.src) (h3 : g.tgt = b.src)
    (ha : a.Iso) (hb : b.Mono) : q.eval g'.ker = q.eval g.ker := by
  have hmap : a.map g.ker = g'.ker := by
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (memMap a g.ker y).mp hy
      obtain ⟨_, hx2⟩ := (memKer g x).mp hx
      refine (memKer g' _).mpr ⟨?_, ?_⟩
      · rw [← h2]
        exact runMem a x
      · rw [hsq, hx2, map_zero]
    · intro y hy
      obtain ⟨hy1, hy2⟩ := (memKer g' y).mp hy
      rw [← h2] at hy1
      obtain ⟨x, hx, rfl⟩ := epiSurj ha.2 hy1
      have hgx : g.run x = 0 := by
        apply monoInj hb
        · rw [← h3]
          exact runMem g x
        · rw [← hsq]
          exact hy2
      rw [h1] at hx
      exact (memMap a g.ker _).mpr ⟨x, (memKer g x).mpr ⟨hx, hgx⟩, rfl⟩
  have hle : g.ker ≤ a.src.full := by
    rw [h1]
    exact kerLeFull g
  have h4 := chargeMapMono q ha.1 hle
  rw [hmap] at h4
  exact h4

open Conjectures.Bsd.SeedC03 in
theorem rankKerSquare (W : Coh) {f f' g g' : W.C.Arr}
    (hcomm : Sheet.Arr.comp g' f = Sheet.Arr.comp f' g)
    (h1 : f.src = g.src) (h2 : f.tgt = g'.src) (h3 : g.tgt = f'.src)
    (hf : (W.η.arr f).Iso) (hf' : (W.η.arr f').Mono) :
    (Sheet.Length.charge W.G).eval (W.η.cut g'.ker) =
      (Sheet.Length.charge W.G).eval (W.η.cut g.ker) := by
  have hd := fun X => (Sheet.Map.Total.all X : W.η.Dom X)
  have hc := congrArg W.η.arr hcomm
  rw [W.η.arr_comp' g' f h2 (hd _) (hd _) (hd _),
    W.η.arr_comp' f' g h3 (hd _) (hd _) (hd _)] at hc
  rw [cutKer W.η g', cutKer W.η g]
  refine chargeKerSquare _ ?_ ?_ ?_ ?_ hf hf'
  · intro x
    exact DFunLike.congr_fun (congrArg Sheet.Arr.run hc) x
  · rw [W.η.src_arr, W.η.src_arr, h1]
  · rw [W.η.tgt_arr, W.η.src_arr, h2]
  · rw [W.η.tgt_arr, W.η.src_arr, h3]

open Conjectures.Bsd.SeedC03 in
theorem copairRun {C : Sheet} (a b : C.Arr) (hab : a.tgt = b.tgt) (z : C.El) :
    (Sheet.Arr.copair a b).run z =
      a.run (C.fst a.src b.src z) + b.run (C.snd a.src b.src z) := by
  have e1 : C.pr a.tgt (b.run (C.snd a.src b.src (C.pr (C.plus a.src b.src) z))) =
      b.run (C.snd a.src b.src z) := by
    rw [C.src_rule (C.snd_rule a.src b.src) z]
    apply C.pr_self
    rw [hab]
    exact runMem b _
  rw [← e1]
  rfl

open Conjectures.Bsd.SeedC03 in
theorem copairInj {C : Sheet} {a b : C.Arr} (hab : a.tgt = b.tgt)
    (hm : (Sheet.Arr.copair a b).Mono) {x1 x2 : C.El} (h1 : x1 ∈ C.fiber a.src)
    (h2 : x2 ∈ C.fiber b.src) (h : a.run x1 + b.run x2 = 0) : x1 = 0 ∧ x2 = 0 := by
  have hz : C.inl a.src b.src x1 + C.inr a.src b.src x2 ∈
      C.fiber (Sheet.Arr.copair a b).src :=
    (C.fiber _).add_mem (C.tgt_rule (C.inl_rule a.src b.src) x1)
      (C.tgt_rule (C.inr_rule a.src b.src) x2)
  have hf : C.fst a.src b.src (C.inl a.src b.src x1 + C.inr a.src b.src x2) = x1 := by
    rw [C.fst_pair, C.pr_self a.src h1]
  have hs : C.snd a.src b.src (C.inl a.src b.src x1 + C.inr a.src b.src x2) = x2 := by
    rw [C.snd_pair, C.pr_self b.src h2]
  have hrun : (Sheet.Arr.copair a b).run
      (C.inl a.src b.src x1 + C.inr a.src b.src x2) = 0 := by
    rw [copairRun a b hab, hf, hs, h]
  have hz0 := monoInj hm hz hrun
  rw [hz0, map_zero] at hf
  rw [hz0, map_zero] at hs
  exact ⟨hf.symm, hs.symm⟩

open Conjectures.Bsd.SeedC03 in
theorem copairSurj {C : Sheet} {a b : C.Arr} (hab : a.tgt = b.tgt)
    (he : (Sheet.Arr.copair a b).Epi) {y : C.El} (hy : y ∈ C.fiber a.tgt) :
    ∃ x1, x1 ∈ C.fiber a.src ∧ ∃ x2, x2 ∈ C.fiber b.src ∧ a.run x1 + b.run x2 = y := by
  obtain ⟨z, _, hz⟩ := epiSurj he hy
  refine ⟨C.fst a.src b.src z, C.tgt_rule (C.fst_rule a.src b.src) z,
    C.snd a.src b.src z, C.tgt_rule (C.snd_rule a.src b.src) z, ?_⟩
  rw [← copairRun a b hab]
  exact hz

open Conjectures.Bsd.SeedC03 in
theorem kerCopair {C : Sheet} {a b a' b' g1 g2 g3 : C.Arr}
    (hab : a.tgt = b.tgt) (hab' : a'.tgt = b'.tgt)
    (hiso : (Sheet.Arr.copair a b).Iso) (hmono' : (Sheet.Arr.copair a' b').Mono)
    (s1 : g1.src = a.src) (s2 : g2.src = b.src) (s3 : g3.src = a.tgt)
    (t1 : g1.tgt = a'.src) (t2 : g2.tgt = b'.src)
    (c1 : ∀ x, g3.run (a.run x) = a'.run (g1.run x))
    (c2 : ∀ x, g3.run (b.run x) = b'.run (g2.run x)) :
    g3.ker = a.map g1.ker ⊔ b.map g2.ker ∧ a.map g1.ker ⊓ b.map g2.ker = ⊥ ∧
      a.Mono ∧ b.Mono := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro y hy
      obtain ⟨hy1, hy2⟩ := (memKer g3 y).mp hy
      rw [s3] at hy1
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ := copairSurj hab hiso.2 hy1
      rw [map_add, c1, c2] at hy2
      have hz := copairInj hab' hmono' (x1 := g1.run x1) (x2 := g2.run x2)
        (by rw [← t1]; exact runMem g1 x1) (by rw [← t2]; exact runMem g2 x2) hy2
      refine (memSup _ _ _).mpr ⟨a.run x1, ?_, b.run x2, ?_, rfl⟩
      · exact (memMap a g1.ker _).mpr
          ⟨x1, (memKer g1 x1).mpr ⟨by rw [s1]; exact hx1, hz.1⟩, rfl⟩
      · exact (memMap b g2.ker _).mpr
          ⟨x2, (memKer g2 x2).mpr ⟨by rw [s2]; exact hx2, hz.2⟩, rfl⟩
    · intro y hy
      obtain ⟨u, hu, v, hv, rfl⟩ := (memSup _ _ y).mp hy
      obtain ⟨x1, hx1, rfl⟩ := (memMap a g1.ker u).mp hu
      obtain ⟨x2, hx2, rfl⟩ := (memMap b g2.ker v).mp hv
      obtain ⟨_, k1⟩ := (memKer g1 x1).mp hx1
      obtain ⟨_, k2⟩ := (memKer g2 x2).mp hx2
      refine (memKer g3 _).mpr ⟨?_, ?_⟩
      · rw [s3]
        exact (C.fiber _).add_mem (runMem a x1) (by rw [hab]; exact runMem b x2)
      · rw [map_add, c1, c2, k1, k2, map_zero, map_zero, add_zero]
  · apply le_bot_iff.mp
    intro y hy
    obtain ⟨hu, hv⟩ := (memInf _ _ y).mp hy
    obtain ⟨x1, hx1, rfl⟩ := (memMap a g1.ker y).mp hu
    obtain ⟨x2, hx2, hx2e⟩ := (memMap b g2.ker _).mp hv
    have m1 : x1 ∈ C.fiber a.src := by
      rw [← s1]
      exact ((memKer g1 x1).mp hx1).1
    have m2 : -x2 ∈ C.fiber b.src := by
      rw [← s2]
      exact (C.fiber _).neg_mem ((memKer g2 x2).mp hx2).1
    have hsum : a.run x1 + b.run (-x2) = 0 := by
      rw [map_neg, hx2e, add_neg_cancel]
    have hz := copairInj hab hiso.1 m1 m2 hsum
    rw [hz.1, map_zero]
    exact (memBot _).mpr rfl
  · show a.ker = ⊥
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨hx1, hx2⟩ := (memKer a x).mp hx
    have hz := copairInj hab hiso.1 hx1 (C.fiber b.src).zero_mem
      (by rw [hx2, map_zero, add_zero])
    exact (memBot _).mpr hz.1
  · show b.ker = ⊥
    apply le_bot_iff.mp
    intro x hx
    obtain ⟨hx1, hx2⟩ := (memKer b x).mp hx
    have hz := copairInj hab hiso.1 (C.fiber a.src).zero_mem hx1
      (by rw [hx2, map_zero, add_zero])
    exact (memBot _).mpr hz.2

open Conjectures.Bsd.SeedC03 in
theorem rankKerCopair (W : Coh) {a b a' b' g1 g2 g3 : W.C.Arr}
    (hab : a.tgt = b.tgt) (hab' : a'.tgt = b'.tgt)
    (hiso : (Sheet.Arr.copair a b).Iso) (hmono' : (Sheet.Arr.copair a' b').Mono)
    (s1 : g1.src = a.src) (s2 : g2.src = b.src) (s3 : g3.src = a.tgt)
    (t1 : g1.tgt = a'.src) (t2 : g2.tgt = b'.src)
    (c1 : Sheet.Arr.comp g3 a = Sheet.Arr.comp a' g1)
    (c2 : Sheet.Arr.comp g3 b = Sheet.Arr.comp b' g2) :
    (Sheet.Length.charge W.G).eval (W.η.cut g3.ker) =
      (Sheet.Length.charge W.G).eval (W.η.cut g1.ker) +
        (Sheet.Length.charge W.G).eval (W.η.cut g2.ker) := by
  obtain ⟨hk, hinf, hma, hmb⟩ := kerCopair hab hab' hiso hmono' s1 s2 s3 t1 t2
    (fun x => DFunLike.congr_fun (congrArg Sheet.Arr.run c1) x)
    (fun x => DFunLike.congr_fun (congrArg Sheet.Arr.run c2) x)
  have hd := fun X => (Sheet.Map.Total.all X : W.η.Dom X)
  have hK1 : g1.ker ≤ a.src.full := by
    rw [← s1]
    exact kerLeFull g1
  have hK2 : g2.ker ≤ b.src.full := by
    rw [← s2]
    exact kerLeFull g2
  have e1 : (Sheet.Length.charge W.G).eval (W.η.cut (a.map g1.ker)) =
      (Sheet.Length.charge W.G).eval (W.η.cut g1.ker) := by
    rw [Conjectures.Bsd.C04RTheoryCompat.cut_map W.η a g1.ker (hd _) (hd _) hK1]
    apply chargeMapMono _ (arrMono W.η hma)
    rw [W.η.src_arr]
    exact Conjectures.Bsd.C04RTheoryCompat.cut_le_full W.η (hd _) hK1
  have e2 : (Sheet.Length.charge W.G).eval (W.η.cut (b.map g2.ker)) =
      (Sheet.Length.charge W.G).eval (W.η.cut g2.ker) := by
    rw [Conjectures.Bsd.C04RTheoryCompat.cut_map W.η b g2.ker (hd _) (hd _) hK2]
    apply chargeMapMono _ (arrMono W.η hmb)
    rw [W.η.src_arr]
    exact Conjectures.Bsd.C04RTheoryCompat.cut_le_full W.η (hd _) hK2
  have e3 : W.η.cut (a.map g1.ker) ⊓ W.η.cut (b.map g2.ker) = ⊥ := by
    rw [← Conjectures.Bsd.C04RTheoryCompat.cut_inf W.η (hd a.tgt) (mapLeFull a _) (by rw [hab]; exact mapLeFull b _), hinf,
      Conjectures.Bsd.C04RTheoryCompat.cut_bot W.η]
  have e4 := (Sheet.Length.charge W.G).val (W.η.cut (a.map g1.ker)) (W.η.cut (b.map g2.ker))
  rw [e3, (Sheet.Length.charge W.G).zero, zero_add, ← Conjectures.Bsd.C04RTheoryCompat.cut_sup W.η, ← hk, e1, e2] at e4
  exact e4

theorem additiveLinear (k : ℝ → ℝ)
    (hadd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → k (u + v) = k u + k v)
    (hnn : ∀ w : ℝ, 0 ≤ w → 0 ≤ k w) :
    ∀ w : ℝ, 0 ≤ w → k w = k 1 * w := by
  have h0 : k 0 = 0 := by
    have h := hadd 0 0 le_rfl le_rfl
    rw [zero_add] at h
    linarith
  have hmono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → k u ≤ k v := by
    intro u v hu huv
    have h := hadd u (v - u) hu (sub_nonneg.mpr huv)
    rw [add_sub_cancel] at h
    have h2 := hnn (v - u) (sub_nonneg.mpr huv)
    linarith
  have hnat : ∀ (n : ℕ) (w : ℝ), 0 ≤ w → k ((n : ℝ) * w) = (n : ℝ) * k w := by
    intro n w hw
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * w = (n : ℝ) * w + w := by
        push_cast
        ring
      rw [e, hadd _ _ (mul_nonneg (Nat.cast_nonneg n) hw) hw, ih]
      push_cast
      ring
  intro w hw
  have hc0 : 0 ≤ k 1 := hnn 1 zero_le_one
  have key : ∀ n : ℕ, (n : ℝ) * |k w - k 1 * w| ≤ k 1 := by
    intro n
    have hnw : 0 ≤ (n : ℝ) * w := mul_nonneg (Nat.cast_nonneg n) hw
    have h1 : ((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * w := Nat.floor_le hnw
    have h2 : (n : ℝ) * w < ((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have e1 : k ((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) = ((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) * k 1 := by
      have h := hnat ⌊(n : ℝ) * w⌋₊ 1 zero_le_one
      rw [mul_one] at h
      exact h
    have e2 : k (((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) + 1) =
        (((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) + 1) * k 1 := by
      have h := hnat (⌊(n : ℝ) * w⌋₊ + 1) 1 zero_le_one
      rw [mul_one] at h
      push_cast at h
      exact h
    have m1 := hmono _ _ (Nat.cast_nonneg ⌊(n : ℝ) * w⌋₊) h1
    have m2 := hmono _ _ hnw h2.le
    rw [hnat n w hw] at m1 m2
    rw [e1] at m1
    rw [e2] at m2
    have m3 : ((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) * k 1 ≤ (n : ℝ) * w * k 1 :=
      mul_le_mul_of_nonneg_right h1 hc0
    have m4 : (n : ℝ) * w * k 1 ≤ (((⌊(n : ℝ) * w⌋₊ : ℕ) : ℝ) + 1) * k 1 :=
      mul_le_mul_of_nonneg_right h2.le hc0
    have m5 : |(n : ℝ) * (k w - k 1 * w)| ≤ k 1 := by
      rw [abs_le]
      constructor <;> nlinarith [m1, m2, m3, m4]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at m5
    exact m5
  by_contra hne
  have hpos : 0 < |k w - k 1 * w| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (k 1 / |k w - k 1 * w|)
  have h := key n
  rw [div_lt_iff₀ hpos] at hn
  linarith

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC04 in
theorem main {W : Coh} [W.Here] {P : GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory] {F G : W.C.RF}
    {m : SlotV → W.C.Arr} (hm : F.IsHom G m) (hF : F.WeakRF P) (hG : G.WeakRF P) :
    Conjectures.Bsd.RadcomC06Faithful.Balanced W F (fun i => (m i).ker) := by
  have hFb : F.BaseRF P := hF.toSharpRF.toPeriodRF.toBaseRF
  have hGb : G.BaseRF P := hG.toSharpRF.toPeriodRF.toBaseRF
  have hFv : F.Valid := Sheet.Table.RFLaws.valid hFb.toRFLaws
  have hGv : G.Valid := Sheet.Table.RFLaws.valid hGb.toRFLaws
  have hsrc : ∀ i, (m i).src = F.obj i := fun i => (hm.on i).src
  have htgt : ∀ i, (m i).tgt = G.obj i := fun i => (hm.on i).tgt
  have hle : ∀ i, (m i).ker ≤ (F.obj i).full := by
    intro i
    have h1 := kerLeFull (m i)
    rw [hsrc i] at h1
    exact h1
  have hrk : ∀ i, W.r ((F.obj i).sub (m i).ker) =
      (Sheet.Length.charge W.G).eval (W.η.cut (m i).ker) :=
    fun i => rankSub W (F.obj i) (hle i)
  refine { le := hle, stable := ?_, saturated := ?_, neutral := ?_, rank := ?_ }
  · intro e y hy
    obtain ⟨x, hx, rfl⟩ := (memMap (F.arr e) _ y).mp hy
    obtain ⟨_, hx2⟩ := (memKer (m (rfNet.src e)) x).mp hx
    refine (memKer (m (rfNet.tgt e)) _).mpr ⟨?_, ?_⟩
    · rw [hsrc, ← (hFv e).tgt]
      exact runMem (F.arr e) x
    · have hc : (m (rfNet.tgt e)).run ((F.arr e).run x) =
          (G.arr e).run ((m (rfNet.src e)).run x) :=
        DFunLike.congr_fun (congrArg Sheet.Arr.run (hm.comm e)) x
      rw [hc, hx2, map_zero]
  · intro i
    have h := saturatedKer W (m i) (by rw [htgt i]; exact hGb.bundle i)
    rw [hsrc i] at h
    exact h
  · intro w
    have h := neutralKer W (m (SlotV.tape w))
      (by rw [hsrc]; exact hFb.tape.neutral w) (by rw [htgt]; exact hGb.tape.neutral w)
    rw [hsrc] at h
    exact h
  · obtain ⟨p, hp, q, hq, hpq⟩ := P.exists_pair
    have hMF := Conjectures.Bsd.C04RTheoryCompat.maxEval_of hF
    have hMG := Conjectures.Bsd.C04RTheoryCompat.maxEval_of hG
    have hadd : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape (u + v))).ker) =
          (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape u)).ker) +
            (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape v)).ker) := by
      intro u v hu hv
      exact rankKerCopair W (a := F.arr (SlotE.tape ⟨p, u, u + v⟩))
        (b := F.arr (SlotE.tape ⟨q, v, u + v⟩))
        (a' := G.arr (SlotE.tape ⟨p, u, u + v⟩)) (b' := G.arr (SlotE.tape ⟨q, v, u + v⟩))
        (g1 := m (SlotV.tape u)) (g2 := m (SlotV.tape v)) (g3 := m (SlotV.tape (u + v)))
        ((hFv (SlotE.tape ⟨p, u, u + v⟩)).tgt.trans (hFv (SlotE.tape ⟨q, v, u + v⟩)).tgt.symm)
        ((hGv (SlotE.tape ⟨p, u, u + v⟩)).tgt.trans (hGv (SlotE.tape ⟨q, v, u + v⟩)).tgt.symm)
        (hFb.tape.two hp hq hpq hu hv)
        (hGb.tape.two hp hq hpq hu hv).1
        ((hsrc _).trans (hFv (SlotE.tape ⟨p, u, u + v⟩)).src.symm)
        ((hsrc _).trans (hFv (SlotE.tape ⟨q, v, u + v⟩)).src.symm)
        ((hsrc _).trans (hFv (SlotE.tape ⟨p, u, u + v⟩)).tgt.symm)
        ((htgt _).trans (hGv (SlotE.tape ⟨p, u, u + v⟩)).src.symm)
        ((htgt _).trans (hGv (SlotE.tape ⟨q, v, u + v⟩)).src.symm)
        (hm.comm (SlotE.tape ⟨p, u, u + v⟩))
        (hm.comm (SlotE.tape ⟨q, v, u + v⟩))
    have hlin := additiveLinear
      (fun w => (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape w)).ker)) hadd
      (fun w _ => lenNonneg _)
    have htape : ∀ w : ℝ, (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape w)).ker) =
        (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape 1)).ker) * max w 0 := by
      intro w
      rcases le_or_gt 0 w with hw | hw
      · rw [max_eq_left hw]
        exact hlin w hw
      · rw [max_eq_right hw.le, mul_zero]
        have h1 : (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape w)).ker) ≤
            (Sheet.Length.charge W.G).eval (W.η.ob (F.obj (SlotV.tape w))).full := by
          have h3 := Sheet.Length.mono (C := W.G) (cutMono W.η (hle (SlotV.tape w)))
          rw [Conjectures.Bsd.C04RTheoryCompat.cut_full W.η (Sheet.Map.Total.all _)] at h3
          exact h3
        have h2 : (Sheet.Length.charge W.G).eval (W.η.ob (F.obj (SlotV.tape w))).full =
            F.ρ * max w 0 := hFb.rank_T w
        rw [max_eq_right hw.le, mul_zero] at h2
        exact le_antisymm (h1.trans h2.le) (lenNonneg _)
    refine ⟨(Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape 1)).ker), ?_⟩
    intro i
    rw [hrk i]
    cases i with
    | tape w => exact htape w
    | slot B w =>
      have hindep : ∀ u v : ℝ, u ≤ v →
          (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.slot B v)).ker) =
            (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.slot B u)).ker) := by
        intro u v huv
        exact rankKerSquare W (f := F.arr (SlotE.slot B ⟨p, u, v⟩))
          (f' := G.arr (SlotE.slot B ⟨p, u, v⟩))
          (g := m (SlotV.slot B u)) (g' := m (SlotV.slot B v))
          (hm.comm (SlotE.slot B ⟨p, u, v⟩))
          ((hFv (SlotE.slot B ⟨p, u, v⟩)).src.trans (hsrc _).symm)
          ((hFv (SlotE.slot B ⟨p, u, v⟩)).tgt.trans (hsrc _).symm)
          ((htgt _).trans (hGv (SlotE.slot B ⟨p, u, v⟩)).src.symm)
          (hF.sharp B hp huv).generic
          (hG.sharp B hp huv).generic.1
      have heval : (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.slot B B.mass)).ker) =
          (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.tape B.mass)).ker) :=
        rankKerSquare W (f := F.arr (SlotE.eval B B.mass))
          (f' := G.arr (SlotE.eval B B.mass))
          (g := m (SlotV.tape B.mass)) (g' := m (SlotV.slot B B.mass))
          (hm.comm (SlotE.eval B B.mass))
          ((hFv (SlotE.eval B B.mass)).src.trans (hsrc _).symm)
          ((hFv (SlotE.eval B B.mass)).tgt.trans (hsrc _).symm)
          ((htgt _).trans (hGv (SlotE.eval B B.mass)).src.symm)
          ⟨hMF.eval_mono le_rfl, hMF.eval_epi le_rfl⟩
          (hMG.eval_mono le_rfl)
      have hw : (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.slot B w)).ker) =
          (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.slot B B.mass)).ker) := by
        rcases le_total w B.mass with h | h
        · exact (hindep w B.mass h).symm
        · exact hindep B.mass w h
      show (Sheet.Length.charge W.G).eval (W.η.cut (m (SlotV.slot B w)).ker) = _ * B.mass
      rw [hw, heval, htape B.mass, max_eq_left B.mass_nonneg]

end Conjectures.Bsd.C04RTheoryKB

theorem Conjectures.Bsd.ClosureP15RKernelBalanced : (∀ {W : Conjectures.Bsd.SeedC03.Coh} [W.Here]
    {P : Conjectures.Bsd.SeedC04.GoodSet} [Conjectures.Bsd.C04RTheoryCompat.SlotTheory]
    {F G : W.C.RF} {m : Conjectures.Bsd.SeedC04.SlotV → W.C.Arr},
    F.IsHom G m → F.WeakRF P → G.WeakRF P →
      Conjectures.Bsd.RadcomC06Faithful.Balanced W F (fun i => (m i).ker)) := by
  intro W _ P _ F G m hm hF hG
  exact Conjectures.Bsd.C04RTheoryKB.main hm hF hG
