import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b

/-! Task L-bsd-closure-p02-dom-charge-mul.
Extended case: the field charge_mul of Place.Extended. Regular case: spec_reg turns the cut into
tape.full * sat. With j the inclusion of the subobject of U: the tape projection times an identity
is mono on A * (tape * B) (RightExact.exact, Rectangle.map_mul and map_swap kill the image of the
line inclusion), A.id-multiples of j keep the charge (Bundle.flat, swap law), and RightExact with
Charge.map gives charge (sat * j.src.full) = d (A * j.src) - d (A.quot sat * j.src). Then d_mul for
the two bundles, with r j.src = 0 from r tape = 0 and the split iso of the generic fibre map. -/

namespace ClosureP02DomChargeMulAux

open Conjectures.Bsd.SeedC03 in
theorem mem_map {C : Sheet} {f : C.Arr} {U : C.Cut} {x : C.El} :
    x ∈ f.map U ↔ ∃ y, y ∈ U ∧ f.run y = x := by
  change x ∈ AddSubgroup.map f.run U.sg ↔ _
  rw [AddSubgroup.mem_map]
  rfl

open Conjectures.Bsd.SeedC03 in
theorem mem_comap {C : Sheet} {f : C.Arr} {U : C.Cut} {x : C.El} :
    x ∈ f.comap U ↔ x ∈ f.src.full ∧ f.run x ∈ U := by
  change x ∈ C.fiber f.src ⊓ AddSubgroup.comap f.run U.sg ↔ _
  rw [AddSubgroup.mem_inf, AddSubgroup.mem_comap]
  rfl

open Conjectures.Bsd.SeedC03 in
theorem mem_bot {C : Sheet} {x : C.El} : x ∈ (⊥ : C.Cut) ↔ x = 0 := by
  change x ∈ (⊥ : AddSubgroup C.El) ↔ _
  exact AddSubgroup.mem_bot

open Conjectures.Bsd.SeedC03 in
theorem mem_ker {C : Sheet} {f : C.Arr} {x : C.El} :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f.run x = 0 := by
  unfold Sheet.Arr.ker
  rw [mem_comap, mem_bot]

open Conjectures.Bsd.SeedC03 in
theorem map_le {C : Sheet} (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_map.mp hx
  exact C.tgt_rule f.good y

open Conjectures.Bsd.SeedC03 in
theorem comap_le {C : Sheet} (f : C.Arr) (U : C.Cut) : f.comap U ≤ f.src.full :=
  fun _ hx => (mem_comap.mp hx).1

open Conjectures.Bsd.SeedC03 in
theorem ker_le {C : Sheet} (f : C.Arr) : f.ker ≤ f.src.full := comap_le f ⊥

open Conjectures.Bsd.SeedC03 in
theorem ker_le_comap {C : Sheet} (f : C.Arr) (Z : C.Cut) : f.ker ≤ f.comap Z := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_ker.mp hx
  refine mem_comap.mpr ⟨h1, ?_⟩
  rw [h2]
  exact Z.sg.zero_mem

open Conjectures.Bsd.SeedC03 in
theorem map_bot {C : Sheet} (f : C.Arr) : f.map ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
  exact mem_bot.mpr (by rw [mem_bot.mp hy, map_zero])

open Conjectures.Bsd.SeedC03 in
theorem map_ker {C : Sheet} (f : C.Arr) : f.map f.ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
  exact mem_bot.mpr (mem_ker.mp hy).2

open Conjectures.Bsd.SeedC03 in
theorem map_comap_of_le_im {C : Sheet} (f : C.Arr) (Z : C.Cut) (h : Z ≤ f.im) :
    f.map (f.comap Z) = Z := by
  apply le_antisymm
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact (mem_comap.mp hy).2
  · intro z hz
    have hz' : z ∈ f.map f.src.full := h hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz'
    exact mem_map.mpr ⟨y, mem_comap.mpr ⟨hy, hz⟩, rfl⟩

open Conjectures.Bsd.SeedC03 in
theorem id_map {C : Sheet} (X : C.Ob) {U : C.Cut} (h : U ≤ X.full) : X.id.map U = U := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have h1 : C.pr X y = y := C.pr_self X (h hy)
    change C.pr X y ∈ U
    rw [h1]
    exact hy
  · intro x hx
    exact mem_map.mpr ⟨x, hx, C.pr_self X (h hx)⟩

open Conjectures.Bsd.SeedC03 in
theorem id_im {C : Sheet} (X : C.Ob) : X.id.im = X.full := by
  apply le_antisymm
  · exact map_le X.id X.id.src.full
  · intro x hx
    exact mem_map.mpr ⟨x, hx, C.pr_self X hx⟩

open Conjectures.Bsd.SeedC03 in
theorem id_ker {C : Sheet} (X : C.Ob) : X.id.ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨h1, h2⟩ := mem_ker.mp hx
  have h3 : C.pr X x = x := C.pr_self X h1
  exact mem_bot.mpr (h3.symm.trans h2)

open Conjectures.Bsd.SeedC03 in
theorem zero_im {C : Sheet} (X Y : C.Ob) : (Sheet.Ob.zero X Y).im = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, -, rfl⟩ := mem_map.mp hz
  exact mem_bot.mpr rfl

open Conjectures.Bsd.SeedC03 in
theorem phi_im {C : Sheet} (φ : C.Cut → ℝ)
    (hφ : ∀ (f : C.Arr) (U : C.Cut), U ≤ f.src.full → φ (f.map U) + φ (U ⊓ f.ker) = φ U)
    (f : C.Arr) : φ f.im + φ f.ker = φ f.src.full := by
  have h := hφ f f.src.full le_rfl
  rw [inf_eq_right.mpr (ker_le f)] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem phi_quot {C : Sheet} [C.Coker] (φ : C.Cut → ℝ)
    (hφ : ∀ (f : C.Arr) (U : C.Cut), U ≤ f.src.full → φ (f.map U) + φ (U ⊓ f.ker) = φ U)
    (X : C.Ob) (U : C.Cut) (hU : U ≤ X.full) : φ (X.quot U).full + φ U = φ X.full := by
  have h := phi_im φ hφ (X.proj U)
  have hsrc : (X.proj U).src = X := Sheet.Coker.proj_src X _ _
  have hepi : (X.proj U).im = (X.proj U).tgt.full := Sheet.Coker.proj_epi X _ _
  have hker : (X.proj U).ker = U := (Sheet.Coker.proj_ker X _ _).trans (inf_eq_left.mpr hU)
  rw [hepi, hker, hsrc] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem cut_mono {C D : Sheet} (F : C.Map D) [F.PP] {U V : C.Cut} (h : U ≤ V) :
    F.cut U ≤ F.cut V := by
  have h1 := Sheet.Map.PP.sup (F := F) U V
  rw [sup_eq_right.mpr h] at h1
  exact sup_eq_right.mp h1.symm

open Conjectures.Bsd.SeedC03 in
theorem cut_bot {C D : Sheet} (F : C.Map D) [F.PP] : F.cut ⊥ = ⊥ := Sheet.Map.PP.bot

open Conjectures.Bsd.SeedC03 in
theorem cut_ker {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) :
    F.cut f.ker = (F.arr f).ker := by
  have h := Sheet.Map.PP.comap (F := F) f ⊥ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) bot_le
  exact h.trans (congrArg (F.arr f).comap (cut_bot F))

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem rho_map {C D : Sheet} [D.Length] (F : C.Map D) [F.Total] [F.PP] (f : C.Arr) (U : C.Cut)
    (h : U ≤ f.src.full) :
    len (F.cut (f.map U)) + len (F.cut (U ⊓ f.ker)) = len (F.cut U) := by
  have hd : ∀ X, F.Dom X := Sheet.Map.Total.all
  have h1 : F.cut (f.map U) = (F.arr f).map (F.cut U) := Sheet.Map.PP.map f U (hd _) (hd _) h
  have h2 : F.cut (U ⊓ f.ker) = F.cut U ⊓ F.cut f.ker :=
    Sheet.Map.PP.inf U f.ker (hd f.src) h (ker_le f)
  have h4 : F.cut U ≤ (F.arr f).src.full := by
    have h5 : F.cut f.src.full = (F.ob f.src).full := Sheet.Map.PP.full f.src (hd _)
    rw [F.src_arr f, ← h5]
    exact cut_mono F h
  rw [h1, h2, cut_ker F f]
  exact Sheet.Arr.len_map_add (F.arr f) h4

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem cut_eq_bot_of_len {D : Sheet} [D.Length] [D.Ranked] {V : D.Cut} (h : len V = 0) :
    V = ⊥ := by
  by_contra hne
  have hlt : (⊥ : D.Cut) < V := bot_lt_iff_ne_bot.mpr hne
  have h1 := Sheet.Ranked.strict hlt
  rw [Sheet.Cut.len_bot, h] at h1
  exact lt_irrefl _ h1

open Conjectures.Bsd.SeedC03 in
theorem mul_le_mul_cut {C : Sheet} [C.Tensor] [C.Rectangle] {U U' V V' : C.Cut}
    (h1 : U ≤ U') (h2 : V ≤ V') : U * V ≤ U' * V' := by
  have a : U * V ≤ U' * V := by
    have h3 := Sheet.Rectangle.sup_mul U U' V
    rw [sup_eq_right.mpr h1] at h3
    rw [h3]
    exact le_sup_left
  have b : U' * V ≤ U' * V' := by
    have h3 := Sheet.Rectangle.mul_sup U' V V'
    rw [sup_eq_right.mpr h2] at h3
    rw [h3]
    exact le_sup_left
  exact a.trans b

open Conjectures.Bsd.SeedC03 in
theorem im_mul {C : Sheet} [C.Tensor] [C.Rectangle] (f g : C.Arr) :
    (f * g).im = f.im * g.im := by
  change (f * g).map (f * g).src.full = f.map f.src.full * g.map g.src.full
  rw [Sheet.Tensor.src_mul, Sheet.Rectangle.full_mul, Sheet.Rectangle.map_mul le_rfl le_rfl]

open Conjectures.Bsd.SeedC03 in
theorem flat_mono {C : Sheet} [C.Tensor] [C.Rectangle] {X : C.Ob} (hX : X.Flat) {f : C.Arr}
    (hf : f.ker = ⊥) : (f * X.id).ker = ⊥ := by
  have hz : Sheet.Exact (Sheet.Ob.zero f.src f.src) f := ⟨rfl, (zero_im _ _).trans hf.symm⟩
  have h := (hX hz).eq
  rw [← h, im_mul, zero_im, Sheet.Rectangle.bot_mul]

open Conjectures.Bsd.SeedC03 in
theorem swap_ker {C : Sheet} [C.Tensor] (X Y : C.Ob) : (X.swap Y).ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨h1, h2⟩ := mem_ker.mp hx
  have hsrc : (X.swap Y).src = X * Y := (Sheet.Tensor.braid_on X Y).src
  rw [hsrc] at h1
  have hb := congrArg (fun g : C.Arr => g.run x) (Sheet.Tensor.braid_braid Y X)
  have hb' : (Sheet.Tensor.braid Y X).run ((Sheet.Tensor.braid X Y).run x) = C.pr (X * Y) x := hb
  have h2' : (Sheet.Tensor.braid X Y).run x = 0 := h2
  rw [h2', map_zero, C.pr_self (X * Y) h1] at hb'
  exact mem_bot.mpr hb'.symm

open Conjectures.Bsd.SeedC03 in
theorem charge_swap {C : Sheet} [C.Tensor] [C.Rectangle] (q : C.Charge) {X Y : C.Ob}
    {U V : C.Cut} (hU : U ≤ X.full) (hV : V ≤ Y.full) : q (V * U) = q (U * V) := by
  have hsrc : (X.swap Y).src = X * Y := (Sheet.Tensor.braid_on X Y).src
  have hle : U * V ≤ (X.swap Y).src.full := by
    rw [hsrc, Sheet.Rectangle.full_mul]
    exact mul_le_mul_cut hU hV
  have h := q.map (X.swap Y) hle
  rw [Sheet.Rectangle.map_swap hU hV, swap_ker, inf_bot_eq, q.zero, add_zero] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem incl_spec {W : Coh} {A B : W.C.Ob} (h : W.Below A B) :
    Sheet.Arr.On (W.incl A B) A B ∧ W.η.arr (W.incl A B) = (W.η.ob A).id := by
  have hI : W.Integral A B (W.η.ob A).id := h.toIntegral
  unfold Coh.incl Coh.lift
  rw [dite_eq_left hI]
  exact hI.lift.choose_spec

open Conjectures.Bsd.SeedC03 in
theorem band_formula {W : Coh} (φ : W.C.Cut → ℝ)
    (hφ : ∀ (f : W.C.Arr) (U : W.C.Cut), U ≤ f.src.full → φ (f.map U) + φ (U ⊓ f.ker) = φ U)
    {L B : W.C.Ob} (hLB : W.Below L B) :
    φ (W.band L B).full + φ L.full = φ B.full + φ ⊥ := by
  obtain ⟨hon, harr⟩ := incl_spec hLB
  have hker : (W.incl L B).ker = ⊥ := by
    have hcut : W.η.cut (W.incl L B).ker = ⊥ := by
      rw [cut_ker W.η (W.incl L B), harr, id_ker]
    have hle : (W.incl L B).ker ≤ L.full := by
      have h1 := ker_le (W.incl L B)
      rwa [hon.src] at h1
    exact (W.bundle_iff L).mp hLB.left hle hcut
  have hle : (W.incl L B).im ≤ B.full := by
    have h1 := map_le (W.incl L B) (W.incl L B).src.full
    rwa [hon.tgt] at h1
  have e1 := phi_im φ hφ (W.incl L B)
  have e2 := phi_quot φ hφ B (W.incl L B).im hle
  rw [hker, hon.src] at e1
  change φ (B.quot (W.incl L B).im).full + φ L.full = φ B.full + φ ⊥
  linarith

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem rho_full {W : Coh} (A : W.C.Ob) : len (W.η.cut A.full) = W.r A := by
  have h : W.η.cut A.full = (W.η.ob A).full := Sheet.Map.PP.full A (Sheet.Map.Total.all A)
  rw [h]
  rfl

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem sat_exists {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (hreg : W.Reg A X) :
    ∃ U, W.Saturated A U ∧ W.η.cut U = X := by
  obtain ⟨U, hUA, hUX⟩ := hreg.lift
  obtain ⟨V, hVQ, hVbot, hVB⟩ := W.exists_torsion (A.quot U)
  have hp0src : (A.proj U).src = A := Sheet.Coker.proj_src A _ _
  have hp0ker : (A.proj U).ker = U := (Sheet.Coker.proj_ker A _ _).trans (inf_eq_left.mpr hUA)
  obtain ⟨U', hU'def⟩ : ∃ U' : W.C.Cut, U' = (A.proj U).comap V := ⟨_, rfl⟩
  have hU'A : U' ≤ A.full := by
    have h1 := comap_le (A.proj U) V
    rwa [hp0src, ← hU'def] at h1
  have hUU' : U ≤ U' := by
    have h1 := ker_le_comap (A.proj U) V
    rwa [hp0ker, ← hU'def] at h1
  have hU'X : W.η.cut U' = X := by
    have h1 : W.η.cut ((A.proj U).comap V) = (W.η.arr (A.proj U)).comap (W.η.cut V) :=
      Sheet.Map.PP.comap (A.proj U) V (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hVQ
    rw [hVbot] at h1
    have h2 := cut_ker W.η (A.proj U)
    rw [hp0ker, hUX] at h2
    rw [hU'def]
    exact h1.trans h2.symm
  refine ⟨U', ⟨hU'A, ?_⟩, hU'X⟩
  rw [W.bundle_iff]
  intro Z hZ hZbot
  have hp1src : (A.proj U').src = A := Sheet.Coker.proj_src A _ _
  have hp1epi : (A.proj U').im = (A.proj U').tgt.full := Sheet.Coker.proj_epi A _ _
  have hp1ker : (A.proj U').ker = U' :=
    (Sheet.Coker.proj_ker A _ _).trans (inf_eq_left.mpr hU'A)
  have hqsrc : ((A.quot U).proj V).src = A.quot U := Sheet.Coker.proj_src _ _ _
  have hqker : ((A.quot U).proj V).ker = V :=
    (Sheet.Coker.proj_ker _ _ _).trans (inf_eq_left.mpr hVQ)
  obtain ⟨Z', hZ'def⟩ : ∃ Z' : W.C.Cut, Z' = (A.proj U').comap Z := ⟨_, rfl⟩
  have hZ'A : Z' ≤ A.full := by
    have h1 := comap_le (A.proj U') Z
    rwa [hp1src, ← hZ'def] at h1
  have hU'Z' : U' ≤ Z' := by
    have h1 := ker_le_comap (A.proj U') Z
    rwa [hp1ker, ← hZ'def] at h1
  have hmapZ' : (A.proj U').map Z' = Z := by
    rw [hZ'def]
    exact map_comap_of_le_im _ _ (by rw [hp1epi]; exact hZ)
  have e1 := rho_map W.η (A.proj U') Z' (by rw [hp1src]; exact hZ'A)
  rw [hmapZ', hZbot, hp1ker, inf_eq_right.mpr hU'Z', hU'X, Sheet.Cut.len_bot, zero_add] at e1
  have e2 := rho_map W.η (A.proj U) Z' (by rw [hp0src]; exact hZ'A)
  rw [hp0ker, inf_eq_right.mpr (hUU'.trans hU'Z'), hUX] at e2
  have e3 : len (W.η.cut ((A.proj U).map Z')) = 0 := by linarith
  have hZ1bot : W.η.cut ((A.proj U).map Z') = ⊥ := cut_eq_bot_of_len e3
  have hZ1le : (A.proj U).map Z' ≤ ((A.quot U).proj V).src.full := by
    rw [hqsrc]
    exact map_le (A.proj U) Z'
  have hZ2bot : W.η.cut (((A.quot U).proj V).map ((A.proj U).map Z')) = ⊥ := by
    have h1 : W.η.cut (((A.quot U).proj V).map ((A.proj U).map Z'))
        = (W.η.arr ((A.quot U).proj V)).map (W.η.cut ((A.proj U).map Z')) :=
      Sheet.Map.PP.map _ _ (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) hZ1le
    rw [h1, hZ1bot, map_bot]
  have hZ2 : ((A.quot U).proj V).map ((A.proj U).map Z') = ⊥ :=
    (W.bundle_iff _).mp hVB (map_le _ _) hZ2bot
  have hZ1V : (A.proj U).map Z' ≤ V := by
    intro z hz
    have hz2 : ((A.quot U).proj V).run z = 0 := by
      have h1 : ((A.quot U).proj V).run z ∈ ((A.quot U).proj V).map ((A.proj U).map Z') :=
        mem_map.mpr ⟨z, hz, rfl⟩
      rw [hZ2] at h1
      exact mem_bot.mp h1
    have h3 : z ∈ ((A.quot U).proj V).ker := mem_ker.mpr ⟨hZ1le hz, hz2⟩
    rw [hqker] at h3
    exact h3
  have hZ'U' : Z' ≤ U' := by
    intro x hx
    rw [hU'def]
    refine mem_comap.mpr ⟨?_, hZ1V (mem_map.mpr ⟨x, hx, rfl⟩)⟩
    rw [hp0src]
    exact hZ'A hx
  rw [← hmapZ']
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
  have hy' : y ∈ (A.proj U').ker := by
    rw [hp1ker]
    exact hZ'U' hy
  exact mem_bot.mpr (mem_ker.mp hy').2

open Conjectures.Bsd.SeedC03 in
theorem sat_spec {W : Coh} {A : W.C.Ob} {X : W.G.Cut} (hreg : W.Reg A X) :
    W.Saturated A (W.sat A X) ∧ W.η.cut (W.sat A X) = X :=
  Classical.epsilon_spec (sat_exists hreg)

open Conjectures.Bsd.SeedC03 in
theorem charge_mul_full {W : Coh} {A : W.C.Ob} {S : W.C.Cut} (hS : S ≤ A.full) (T : W.C.Ob) :
    W.charge (S * T.full) + W.d (A.quot S * T) = W.d (A * T) := by
  have hi_tgt : (A.incl S).tgt = A := Sheet.Reg.incl_tgt A _ _
  have hi_im : (A.incl S).im = S := (Sheet.Reg.incl_im A _ _).trans (inf_eq_left.mpr hS)
  have hp_src : (A.proj S).src = A := Sheet.Coker.proj_src A _ _
  have hp_epi : (A.proj S).Epi := Sheet.Coker.proj_epi A _ _
  have hp_ker : (A.proj S).ker = S := (Sheet.Coker.proj_ker A _ _).trans (inf_eq_left.mpr hS)
  have hex : Sheet.Exact (A.incl S) (A.proj S) :=
    ⟨hi_tgt.trans hp_src.symm, hi_im.trans hp_ker.symm⟩
  have hex2 : Sheet.Exact (A.incl S * T.id) (A.proj S * T.id) :=
    Sheet.RightExact.exact T hex hp_epi
  have hepi2 : (A.proj S * T.id).im = (A.proj S * T.id).tgt.full :=
    Sheet.RightExact.epi T hp_epi
  have him : (A.incl S * T.id).im = S * T.full := by
    change (A.incl S * T.id).map (A.incl S * T.id).src.full = S * T.full
    rw [Sheet.Tensor.src_mul, Sheet.Rectangle.full_mul, Sheet.Rectangle.map_mul le_rfl le_rfl]
    change (A.incl S).im * T.id.im = S * T.full
    rw [hi_im, id_im]
  have hker : (A.proj S * T.id).ker = S * T.full := hex2.eq.symm.trans him
  have key := W.charge.map (A.proj S * T.id) (U := (A.proj S * T.id).src.full) le_rfl
  have e_im : (A.proj S * T.id).map (A.proj S * T.id).src.full = (A.quot S * T).full := by
    change (A.proj S * T.id).im = _
    rw [hepi2, Sheet.Tensor.tgt_mul]
    rfl
  have e_ker : (A.proj S * T.id).src.full ⊓ (A.proj S * T.id).ker = S * T.full := by
    rw [inf_eq_right.mpr (ker_le _), hker]
  have e_src : (A.proj S * T.id).src.full = (A * T).full := by
    rw [Sheet.Tensor.src_mul, hp_src]
    rfl
  rw [e_im, e_ker, e_src] at key
  change W.charge (S * T.full) + W.charge (A.quot S * T).full = W.charge (A * T).full
  linarith

open Conjectures.Bsd.SeedC03 in
theorem below_tape {W : Coh} (v : W.Place) {h : ℝ} (hh : 0 ≤ h) : W.Below (v.line (-h)) 1 := by
  have h1 := v.mono (show -h ≤ 0 by linarith)
  rwa [v.zero] at h1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem tape_r {W : Coh} (v : W.Place) {h : ℝ} (hh : 0 ≤ h) :
    W.r (W.band (v.line (-h)) 1) = 0 := by
  have key : len (W.η.cut (W.band (v.line (-h)) 1).full) + len (W.η.cut (v.line (-h)).full)
      = len (W.η.cut (1 : W.C.Ob).full) + len (W.η.cut ⊥) :=
    band_formula (fun U => len (W.η.cut U)) (rho_map W.η) (below_tape v hh)
  rw [rho_full, rho_full, rho_full, cut_bot, Sheet.Cut.len_bot] at key
  have h1 : W.η.ob 1 = 1 := by
    have h2 := (v.isLine 0).eta
    rwa [v.zero] at h2
  have h3 : W.r (v.line (-h)) = W.r 1 := by
    unfold Coh.r
    rw [(v.isLine (-h)).eta, h1]
  linarith

open Conjectures.Bsd.SeedC03 in
theorem tape_ker {W : Coh} {L : W.C.Ob} (hL : W.Below L 1) (A B : W.C.Ob) :
    (W.bandProj L 1 * (A * (W.band L 1 * B)).id).ker = ⊥ := by
  obtain ⟨hon, -⟩ := incl_spec hL
  have hile : (W.incl L 1).im ≤ (1 : W.C.Ob).full := by
    have h1 := map_le (W.incl L 1) (W.incl L 1).src.full
    rwa [hon.tgt] at h1
  have hsrc : (W.bandProj L 1).src = 1 := Sheet.Coker.proj_src _ _ _
  have hepi : (W.bandProj L 1).Epi := Sheet.Coker.proj_epi _ _ _
  have hker : (W.bandProj L 1).ker = (W.incl L 1).im :=
    (Sheet.Coker.proj_ker _ _ _).trans (inf_eq_left.mpr hile)
  have hex : Sheet.Exact (W.incl L 1) (W.bandProj L 1) := ⟨hon.tgt.trans hsrc.symm, hker.symm⟩
  have k1 : (W.band L 1).full * (W.incl L 1).im = ⊥ := by
    have h1 : (W.bandProj L 1 * (1 : W.C.Ob).id).map
        ((W.bandProj L 1).src.full * (W.incl L 1).im)
        = (W.bandProj L 1).map (W.bandProj L 1).src.full * (1 : W.C.Ob).id.map (W.incl L 1).im :=
      Sheet.Rectangle.map_mul le_rfl hile
    have h2 : (W.bandProj L 1).map (W.bandProj L 1).src.full = (W.band L 1).full := hepi
    rw [id_map _ hile, h2] at h1
    rw [← h1, Sheet.Tensor.id_one, mul_one, hsrc, Sheet.Rectangle.full_one, one_mul, ← hker,
      map_ker]
  have k2 : (W.incl L 1).im * (A.full * (W.band L 1).full) = ⊥ := by
    have h1 := Sheet.Rectangle.map_swap (X := A * W.band L 1) (Y := (1 : W.C.Ob))
      (U := A.full * (W.band L 1).full) (V := (W.incl L 1).im)
      (le_of_eq (Sheet.Rectangle.full_mul A (W.band L 1)).symm) hile
    rw [← h1, mul_assoc, k1, Sheet.Rectangle.mul_bot, map_bot]
  have k3 : (W.incl L 1 * (A * (W.band L 1 * B)).id).im = ⊥ := by
    rw [im_mul, id_im, Sheet.Rectangle.full_mul, Sheet.Rectangle.full_mul, ← mul_assoc A.full,
      ← mul_assoc (W.incl L 1).im, k2, Sheet.Rectangle.bot_mul]
  have hE := Sheet.RightExact.exact (A * (W.band L 1 * B)) hex hepi
  rw [← hE.eq, k3]

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem rank_mul {W : Coh} (X Y : W.C.Ob) : W.r (X * Y) = W.r X * W.r Y := by
  have hon := W.η.splits.split_on X Y
  have hiso := W.η.splits.split_iso X Y (Sheet.Map.Total.all X) (Sheet.Map.Total.all Y)
  have h := Sheet.Arr.len_map_add (W.η.splits.split X Y)
    (le_refl (W.η.splits.split X Y).src.full)
  have h1 : (W.η.splits.split X Y).map (W.η.splits.split X Y).src.full
      = (W.η.splits.split X Y).tgt.full := hiso.2
  have h2 : (W.η.splits.split X Y).ker = ⊥ := hiso.1
  rw [h1, h2, inf_bot_eq, Sheet.Cut.len_bot, add_zero, hon.src, hon.tgt,
    Sheet.Rectangle.full_mul] at h
  have h3 := Sheet.ProductLength.len_mul (C := W.G) (X := W.η.ob X) (Y := W.η.ob Y)
    (U := (W.η.ob X).full) (V := (W.η.ob Y).full) le_rfl le_rfl
  rw [h3] at h
  exact h.symm

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem core {W : Coh} {L A B : W.C.Ob} {S : W.C.Cut} (hL : W.Below L 1)
    (hT : W.r (W.band L 1) = 0) (hA : W.Bundle A) (hS_le : S ≤ A.full)
    (hS_b : W.Bundle (A.quot S)) (j : W.C.Arr) (hj_tgt : j.tgt = W.band L 1 * B)
    (hj_ker : j.ker = ⊥) :
    W.charge ((W.band L 1).full * S * j.im) = len (W.η.cut S) * W.charge j.im := by
  have hU : j.im ≤ (W.band L 1 * B).full := by
    have h1 := map_le j j.src.full
    rwa [hj_tgt] at h1
  have hSU : S * j.im ≤ (A * (W.band L 1 * B)).full := by
    rw [Sheet.Rectangle.full_mul]
    exact mul_le_mul_cut hS_le hU
  have hsrc : (W.bandProj L 1).src = 1 := Sheet.Coker.proj_src _ _ _
  have hepi : (W.bandProj L 1).map (W.bandProj L 1).src.full = (W.band L 1).full :=
    Sheet.Coker.proj_epi _ _ _
  have e1 : (W.bandProj L 1 * (A * (W.band L 1 * B)).id).map
      ((W.bandProj L 1).src.full * (S * j.im))
      = (W.bandProj L 1).map (W.bandProj L 1).src.full
        * (A * (W.band L 1 * B)).id.map (S * j.im) :=
    Sheet.Rectangle.map_mul le_rfl hSU
  rw [id_map _ hSU, hepi, hsrc, Sheet.Rectangle.full_one, one_mul] at e1
  have c1 : W.charge ((W.band L 1).full * S * j.im) = W.charge (S * j.im) := by
    have hle : S * j.im ≤ (W.bandProj L 1 * (A * (W.band L 1 * B)).id).src.full := by
      rw [Sheet.Tensor.src_mul, hsrc, one_mul]
      exact hSU
    have h1 := W.charge.map (W.bandProj L 1 * (A * (W.band L 1 * B)).id) hle
    rw [e1, tape_ker hL A B, inf_bot_eq, W.charge.zero, add_zero, ← mul_assoc] at h1
    exact h1
  have c2 : W.charge (S * j.im) = W.charge (S * j.src.full) := by
    have s1 : W.charge (S * j.im) = W.charge (j.im * S) := charge_swap W.charge hU hS_le
    have s2 : W.charge (j.src.full * S) = W.charge (S * j.src.full) :=
      charge_swap W.charge hS_le (le_refl j.src.full)
    have e2 : (j * A.id).map (j.src.full * S) = j.map j.src.full * A.id.map S :=
      Sheet.Rectangle.map_mul le_rfl hS_le
    rw [id_map _ hS_le] at e2
    have hle : j.src.full * S ≤ (j * A.id).src.full := by
      rw [Sheet.Tensor.src_mul, Sheet.Rectangle.full_mul]
      exact mul_le_mul_cut le_rfl hS_le
    have h1 := W.charge.map (j * A.id) hle
    rw [e2, flat_mono hA.flat hj_ker, inf_bot_eq, W.charge.zero, add_zero] at h1
    rw [s1, ← s2]
    exact h1
  have c3 := charge_mul_full hS_le j.src
  have d1 := W.d_mul hA j.src
  have d2 := W.d_mul hS_b j.src
  have r1 : len (W.η.cut (A.quot S).full) + len (W.η.cut S) = len (W.η.cut A.full) :=
    phi_quot (fun U => len (W.η.cut U)) (rho_map W.η) A S hS_le
  rw [rho_full, rho_full] at r1
  have r2 : W.r j.src = 0 := by
    have h1 := rho_map W.η j j.src.full le_rfl
    rw [hj_ker, inf_bot_eq, cut_bot, Sheet.Cut.len_bot, add_zero, rho_full] at h1
    have h2 : len (W.η.cut (j.map j.src.full)) ≤ len (W.η.cut (W.band L 1 * B).full) :=
      len_mono (cut_mono W.η hU)
    rw [rho_full, rank_mul, hT, zero_mul] at h2
    have h3 := Sheet.Cut.len_nonneg (W.η.cut (j.map j.src.full))
    linarith
  have d3 : W.charge j.im = W.d j.src := by
    have h1 := W.charge.map j (le_refl j.src.full)
    rw [hj_ker, inf_bot_eq, W.charge.zero, add_zero] at h1
    exact h1
  rw [c1, c2, d3]
  linear_combination c3 + d1 - d2 + (W.d A - W.d (A.quot S)) * r2 - W.d j.src * r1

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR in
theorem main_reg {W : Coh} (v : W.Place) (A B : W.C.Ob) (X : W.G.Cut) (U : W.C.Cut) (h : ℝ)
    (hh : 0 ≤ h) (hreg : W.Reg A X) (hU : U ≤ (v.red h B).full) :
    W.charge (v.spec h A X * U) = len X * W.charge U := by
  rw [v.spec_reg hh hreg]
  obtain ⟨⟨hS_le, hS_b⟩, hS_cut⟩ := sat_spec hreg
  have hU' : U ≤ (W.band (v.line (-h)) 1 * B).full := hU
  have hj_ker : ((W.band (v.line (-h)) 1 * B).incl U).Mono := Sheet.Reg.incl_mono _ _ _
  have hj_im : ((W.band (v.line (-h)) 1 * B).incl U).im = U :=
    (Sheet.Reg.incl_im _ _ _).trans (inf_eq_left.mpr hU')
  have key := core (B := B) (below_tape v hh) (tape_r v hh) hreg.bundle hS_le hS_b
    ((W.band (v.line (-h)) 1 * B).incl U) (Sheet.Reg.incl_tgt _ _ _) hj_ker
  rw [hj_im, hS_cut] at key
  exact key

end ClosureP02DomChargeMulAux

theorem Conjectures.Bsd.ClosureP02DomChargeMul : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Strict] (v : W.Place) (A B : W.C.Ob) (X : W.G.Cut) (U : W.C.Cut) (h : ℝ), v.Dom A X → 0 ≤ h → W.Bundle B → U ≤ (v.red h B).full → W.charge (v.spec h A X * U) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.len X * W.charge U) := by
  intro W _ v A B X U h hdom hh hB hU
  rcases hdom.ok with hext | hreg
  · exact hext.charge_mul hh hdom.toHost hB hU
  · exact ClosureP02DomChargeMulAux.main_reg v A B X U h hh hreg hU
