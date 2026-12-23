import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b

/-! Task L-bsd-closure-p02-dom-exchange.
Extended case: the field exchange of Place.Extended. Regular case: spec_reg turns the cut into
tape.full * sat. The cut sat is saturated (exists_torsion, bundle_iff, PP laws), so its quotient
is a bundle and hence flat (Bundle.flat). Flatness with RightExact.exact, Rectangle.map_mul,
Tensor.comp_mul_comp and the braid laws gives the exchange for sat inside A * red. The tape
factor then passes through the intersection, because the projection of the unit onto the tape,
tensored with A * red, is injective (RightExact.exact, Rectangle.map_swap, Tensor.braid_braid). -/

namespace ClosureP02DomExchangeAux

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
theorem mem_inf {C : Sheet} {U V : C.Cut} {x : C.El} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := by
  change x ∈ U.sg ⊓ V.sg ↔ _
  rw [AddSubgroup.mem_inf]
  rfl

open Conjectures.Bsd.SeedC03 in
theorem mem_ker {C : Sheet} {f : C.Arr} {x : C.El} :
    x ∈ f.ker ↔ x ∈ f.src.full ∧ f.run x = 0 := by
  unfold Sheet.Arr.ker
  rw [mem_comap, mem_bot]

open Conjectures.Bsd.SeedC03 in
theorem mem_im {C : Sheet} {f : C.Arr} {x : C.El} :
    x ∈ f.im ↔ ∃ y, y ∈ f.src.full ∧ f.run y = x := by
  unfold Sheet.Arr.im
  rw [mem_map]

open Conjectures.Bsd.SeedC03 in
theorem map_le {C : Sheet} (f : C.Arr) (U : C.Cut) : f.map U ≤ f.tgt.full := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_map.mp hx
  exact C.tgt_rule f.good y

open Conjectures.Bsd.SeedC03 in
theorem im_le {C : Sheet} (f : C.Arr) : f.im ≤ f.tgt.full := map_le f f.src.full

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
theorem id_map {C : Sheet} {X : C.Ob} {V : C.Cut} (h : V ≤ X.full) : X.id.map V = V := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have e : X.id.run y = y := C.pr_self X (h hy)
    rw [e]
    exact hy
  · intro x hx
    exact mem_map.mpr ⟨x, hx, C.pr_self X (h hx)⟩

open Conjectures.Bsd.SeedC03 in
theorem id_im {C : Sheet} (X : C.Ob) : X.id.im = X.full := id_map (X := X) le_rfl

open Conjectures.Bsd.SeedC03 in
theorem zero_im {C : Sheet} (X Y : C.Ob) : (X.zero Y).im = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  obtain ⟨y, -, rfl⟩ := mem_im.mp hz
  exact mem_bot.mpr rfl

open Conjectures.Bsd.SeedC03 in
theorem arr_ext {C : Sheet} {f g : C.Arr} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hr : f.run = g.run) : f = g := by
  obtain ⟨a1, b1, r1, g1⟩ := f
  obtain ⟨a2, b2, r2, g2⟩ := g
  dsimp only at hs ht hr
  subst hs
  subst ht
  subst hr
  rfl

open Conjectures.Bsd.SeedC03 in
theorem comp_id_right {C : Sheet} (f : C.Arr) : Sheet.Arr.comp f f.src.id = f := by
  refine arr_ext (f := Sheet.Arr.comp f f.src.id) (g := f) rfl rfl ?_
  ext x
  exact C.src_rule f.good x

open Conjectures.Bsd.SeedC03 in
theorem comp_id_left {C : Sheet} (f : C.Arr) : Sheet.Arr.comp f.tgt.id f = f := by
  refine arr_ext (f := Sheet.Arr.comp f.tgt.id f) (g := f) rfl rfl ?_
  ext x
  exact C.pr_self f.tgt (C.tgt_rule f.good x)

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
theorem mul_eq_comp_left {C : Sheet} [C.Tensor] (f g : C.Arr) :
    f * g = Sheet.Arr.comp (f * g.tgt.id) (f.src.id * g) := by
  have h := Sheet.Tensor.comp_mul_comp (f := f) (g := f.src.id) (h := g.tgt.id) (k := g) rfl rfl
  rw [comp_id_right f, comp_id_left g] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem mul_eq_comp_right {C : Sheet} [C.Tensor] (f g : C.Arr) :
    f * g = Sheet.Arr.comp (f.tgt.id * g) (f * g.src.id) := by
  have h := Sheet.Tensor.comp_mul_comp (f := f.tgt.id) (g := f) (h := g) (k := g.src.id) rfl rfl
  rw [comp_id_left f, comp_id_right g] at h
  exact h

open Conjectures.Bsd.SeedC03 in
theorem im_mul {C : Sheet} [C.Tensor] [C.Rectangle] (f g : C.Arr) :
    (f * g).im = f.im * g.im := by
  change (f * g).map (f * g).src.full = f.map f.src.full * g.map g.src.full
  rw [Sheet.Tensor.src_mul, Sheet.Rectangle.full_mul]
  exact Sheet.Rectangle.map_mul le_rfl le_rfl

open Conjectures.Bsd.SeedC03 in
theorem flat_mono_right {C : Sheet} [C.Tensor] [C.Rectangle] {N : C.Ob} (hN : N.Flat)
    {j : C.Arr} (hj : j.ker = ⊥) : (j * N.id).ker = ⊥ := by
  have hex : Sheet.Exact (j.src.zero j.src) j := ⟨rfl, (zero_im _ _).trans hj.symm⟩
  have h := (hN hex).eq
  rw [im_mul, zero_im, Sheet.Rectangle.bot_mul] at h
  exact h.symm

open Conjectures.Bsd.SeedC03 in
theorem flat_mono_left {C : Sheet} [C.Tensor] [C.Rectangle] {N : C.Ob} (hN : N.Flat)
    {j : C.Arr} (hj : j.ker = ⊥) {z : C.El} (hz : z ∈ (N * j.src).full)
    (h0 : (N.id * j).run z = 0) : z = 0 := by
  have hm : (j * N.id).ker = ⊥ := flat_mono_right hN hj
  have hon := Sheet.Tensor.braid_on N j.src
  have hnat := congrArg (fun k : C.Arr => k.run z) (Sheet.Tensor.braid_nat N.id j)
  have hnat' : (Sheet.Tensor.braid N j.tgt).run ((N.id * j).run z)
      = (j * N.id).run ((Sheet.Tensor.braid N j.src).run z) := hnat
  rw [h0, map_zero] at hnat'
  have e2 : (Sheet.Tensor.braid N j.src).run z ∈ (j * N.id).ker := by
    refine mem_ker.mpr ⟨?_, hnat'.symm⟩
    have ht := C.tgt_rule (Sheet.Tensor.braid N j.src).good z
    rw [hon.tgt] at ht
    rw [Sheet.Tensor.src_mul]
    exact ht
  rw [hm] at e2
  have e3 := congrArg (fun k : C.Arr => k.run z) (Sheet.Tensor.braid_braid j.src N)
  have e4 : (Sheet.Tensor.braid j.src N).run ((Sheet.Tensor.braid N j.src).run z)
      = C.pr (N * j.src) z := e3
  rw [mem_bot.mp e2, map_zero, C.pr_self _ hz] at e4
  exact e4.symm

open Conjectures.Bsd.SeedC03 in
theorem purity_core {C : Sheet} [C.Tensor] [C.RightExact] [C.Rectangle] {iS pS j : C.Arr}
    (hmid : iS.tgt = pS.src) (hex : iS.im = pS.ker) (hepi : pS.Epi)
    (hfl : pS.tgt.Flat) (hjm : j.ker = ⊥) :
    iS.im * j.tgt.full ⊓ pS.src.full * j.im ≤ iS.im * j.im := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_inf.mp hx
  have s1 : pS.src.full * j.im = (pS.src.id * j).im := by
    rw [im_mul, id_im]
  rw [s1] at hx2
  rw [hex] at hx1
  obtain ⟨y, hy, rfl⟩ := mem_im.mp hx2
  have s2 : (pS * j.tgt.id).run ((pS.src.id * j).run y) = 0 := by
    have hm := Sheet.Rectangle.map_mul (f := pS) (g := j.tgt.id) (U := pS.ker)
      (V := j.tgt.full) (ker_le pS) le_rfl
    rw [map_ker, Sheet.Rectangle.bot_mul] at hm
    have hmem : (pS * j.tgt.id).run ((pS.src.id * j).run y)
        ∈ (pS * j.tgt.id).map (pS.ker * j.tgt.full) := mem_map.mpr ⟨_, hx1, rfl⟩
    rw [hm] at hmem
    exact mem_bot.mp hmem
  have s3 : (pS.tgt.id * j).run ((pS * j.src.id).run y) = 0 := by
    have e := (mul_eq_comp_left pS j).symm.trans (mul_eq_comp_right pS j)
    have e' := congrArg (fun k : C.Arr => k.run y) e
    have e'' : (pS * j.tgt.id).run ((pS.src.id * j).run y)
        = (pS.tgt.id * j).run ((pS * j.src.id).run y) := e'
    rw [← e'']
    exact s2
  have hy' : y ∈ (pS.src * j.src).full := by
    have h1 := hy
    rw [Sheet.Tensor.src_mul] at h1
    exact h1
  have s4 : (pS * j.src.id).run y = 0 := by
    refine flat_mono_left hfl hjm ?_ s3
    have ht := C.tgt_rule (pS * j.src.id).good y
    rw [Sheet.Tensor.tgt_mul] at ht
    exact ht
  have s5 : y ∈ (pS * j.src.id).ker := by
    refine mem_ker.mpr ⟨?_, s4⟩
    rw [Sheet.Tensor.src_mul]
    exact hy'
  have hE0 : Sheet.Exact iS pS := ⟨hmid, hex⟩
  have hE := (Sheet.RightExact.exact j.src hE0 hepi).eq
  rw [← hE] at s5
  obtain ⟨w, hw, rfl⟩ := mem_im.mp s5
  have e6 := mul_eq_comp_right iS j
  rw [hmid] at e6
  have e7 : (pS.src.id * j).run ((iS * j.src.id).run w) = (iS * j).run w :=
    (congrArg (fun k : C.Arr => k.run w) e6).symm
  rw [e7, ← im_mul]
  refine mem_im.mpr ⟨w, ?_, rfl⟩
  have h1 := hw
  rw [Sheet.Tensor.src_mul] at h1 ⊢
  exact h1

open Conjectures.Bsd.SeedC03 in
theorem unit_quot_inf {C : Sheet} [C.Tensor] [C.RightExact] [C.Rectangle] {i0 p : C.Arr}
    (hmid : i0.tgt = p.src) (hex : i0.im = p.ker) (hepi : p.Epi) (hsrc : p.src = 1)
    (M : C.Ob) (hkill : i0.im * M.full = ⊥) {V1 V2 : C.Cut} (h1 : V1 ≤ M.full)
    (h2 : V2 ≤ M.full) :
    p.tgt.full * V1 ⊓ p.tgt.full * V2 ≤ p.tgt.full * (V1 ⊓ V2) := by
  have hfull : p.src.full = 1 := by
    rw [hsrc]
    exact Sheet.Rectangle.full_one
  have himg : p.map p.src.full = p.tgt.full := hepi
  have key : ∀ V : C.Cut, V ≤ M.full → (p * M.id).map V = p.tgt.full * V := by
    intro V hV
    have hm := Sheet.Rectangle.map_mul (f := p) (g := M.id) (U := p.src.full) (V := V) le_rfl hV
    rw [himg, id_map hV, hfull, one_mul] at hm
    exact hm
  have hker : (p * M.id).ker = ⊥ := by
    have hE0 : Sheet.Exact i0 p := ⟨hmid, hex⟩
    have hE := (Sheet.RightExact.exact M hE0 hepi).eq
    rw [im_mul, id_im, hkill] at hE
    exact hE.symm
  rw [← key V1 h1, ← key V2 h2, ← key (V1 ⊓ V2) (inf_le_left.trans h1)]
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_inf.mp hx
  obtain ⟨y1, hy1, rfl⟩ := mem_map.mp hx1
  obtain ⟨y2, hy2, e⟩ := mem_map.mp hx2
  have hsub : y1 - y2 ∈ (p * M.id).ker := by
    refine mem_ker.mpr ⟨?_, ?_⟩
    · rw [Sheet.Tensor.src_mul, hsrc, one_mul]
      exact (C.fiber M).sub_mem (h1 hy1) (h2 hy2)
    · rw [map_sub, e, sub_self]
  rw [hker] at hsub
  have hy : y1 = y2 := sub_eq_zero.mp (mem_bot.mp hsub)
  refine mem_map.mpr ⟨y1, mem_inf.mpr ⟨hy1, ?_⟩, rfl⟩
  rw [hy]
  exact hy2

open Conjectures.Bsd.SeedC03 in
theorem ker_mul_tgt {C : Sheet} [C.Tensor] [C.Rectangle] {p : C.Arr} (hepi : p.Epi)
    (hsrc : p.src = 1) : p.ker * p.tgt.full = ⊥ := by
  have hfull : p.src.full = 1 := by
    rw [hsrc]
    exact Sheet.Rectangle.full_one
  have hid : p.src.id = 1 := by
    rw [hsrc]
    exact Sheet.Tensor.id_one
  have himg : p.map p.src.full = p.tgt.full := hepi
  have hm := Sheet.Rectangle.map_mul (f := p.src.id) (g := p) (U := p.ker) (V := p.src.full)
    (ker_le p) le_rfl
  rw [himg, id_map (ker_le p), hid, one_mul, hfull, mul_one, map_ker] at hm
  exact hm.symm

open Conjectures.Bsd.SeedC03 in
theorem ker_mul_mid {C : Sheet} [C.Tensor] [C.Rectangle] {p : C.Arr} (hepi : p.Epi)
    (hsrc : p.src = 1) (A : C.Ob) : p.ker * (A.full * p.tgt.full) = ⊥ := by
  have hfull : p.src.full = 1 := by
    rw [hsrc]
    exact Sheet.Rectangle.full_one
  have hid : p.src.id = 1 := by
    rw [hsrc]
    exact Sheet.Tensor.id_one
  have hon := Sheet.Tensor.braid_on A p.tgt
  have hV : A.full * p.tgt.full ≤ (Sheet.Tensor.braid A p.tgt).src.full := by
    rw [hon.src, Sheet.Rectangle.full_mul]
  have hm := Sheet.Rectangle.map_mul (f := p.src.id) (g := Sheet.Tensor.braid A p.tgt)
    (U := p.ker) (V := A.full * p.tgt.full) (ker_le p) hV
  have hsw : (Sheet.Tensor.braid A p.tgt).map (A.full * p.tgt.full) = p.tgt.full * A.full :=
    Sheet.Rectangle.map_swap (X := A) (Y := p.tgt) le_rfl le_rfl
  rw [hsw, id_map (ker_le p), hid, one_mul, ← mul_assoc p.ker p.tgt.full A.full,
    ker_mul_tgt hepi hsrc, Sheet.Rectangle.bot_mul] at hm
  apply le_antisymm _ bot_le
  intro x hx
  have hx0 : (Sheet.Tensor.braid A p.tgt).run x = 0 := by
    have hmem : (Sheet.Tensor.braid A p.tgt).run x
        ∈ (Sheet.Tensor.braid A p.tgt).map (p.ker * (A.full * p.tgt.full)) :=
      mem_map.mpr ⟨x, hx, rfl⟩
    rw [hm] at hmem
    exact mem_bot.mp hmem
  have hxf : x ∈ (A * p.tgt).full := by
    have h2 := mul_le_mul_cut (ker_le p) (le_refl (A.full * p.tgt.full)) hx
    rw [hfull, one_mul, ← Sheet.Rectangle.full_mul] at h2
    exact h2
  have hbb := congrArg (fun k : C.Arr => k.run x) (Sheet.Tensor.braid_braid p.tgt A)
  have hbb' : (Sheet.Tensor.braid p.tgt A).run ((Sheet.Tensor.braid A p.tgt).run x)
      = C.pr (A * p.tgt) x := hbb
  rw [hx0, map_zero, C.pr_self _ hxf] at hbb'
  exact mem_bot.mpr hbb'.symm

open Conjectures.Bsd.SeedC03 in
theorem ker_mul_all {C : Sheet} [C.Tensor] [C.Rectangle] {p : C.Arr} (hepi : p.Epi)
    (hsrc : p.src = 1) (A B : C.Ob) : p.ker * (A * (p.tgt * B)).full = ⊥ := by
  rw [Sheet.Rectangle.full_mul A (p.tgt * B), Sheet.Rectangle.full_mul p.tgt B,
    ← mul_assoc A.full p.tgt.full B.full, ← mul_assoc p.ker (A.full * p.tgt.full) B.full,
    ker_mul_mid hepi hsrc A, Sheet.Rectangle.bot_mul]

open Conjectures.Bsd.SeedC03 in
theorem key_core {C : Sheet} [C.Tensor] [C.RightExact] [C.Rectangle] {i0 p iS pS j : C.Arr}
    (hmid0 : i0.tgt = p.src) (hex0 : i0.im = p.ker) (hepi0 : p.Epi) (hsrc0 : p.src = 1)
    (hmid : iS.tgt = pS.src) (hex : iS.im = pS.ker) (hepi : pS.Epi)
    (hfl : pS.tgt.Flat) (hjm : j.ker = ⊥) (B : C.Ob) (hjt : j.tgt = p.tgt * B) :
    (p.tgt.full * iS.im) * (p.tgt * B).full ⊓ (p.tgt * pS.src).full * j.im
      = (p.tgt.full * iS.im) * j.im := by
  have hpur := purity_core hmid hex hepi hfl hjm
  rw [hjt] at hpur
  have hSle : iS.im ≤ pS.src.full := by
    rw [← hmid]
    exact im_le iS
  have hUle : j.im ≤ (p.tgt * B).full := by
    rw [← hjt]
    exact im_le j
  apply le_antisymm
  · have e1 : p.tgt.full * iS.im * (p.tgt * B).full
        = p.tgt.full * (iS.im * (p.tgt * B).full) := mul_assoc _ _ _
    have e2 : (p.tgt * pS.src).full * j.im = p.tgt.full * (pS.src.full * j.im) := by
      rw [Sheet.Rectangle.full_mul p.tgt pS.src, mul_assoc]
    rw [e1, e2]
    have hM : (pS.src * (p.tgt * B)).full = pS.src.full * (p.tgt * B).full :=
      Sheet.Rectangle.full_mul _ _
    have hkill : i0.im * (pS.src * (p.tgt * B)).full = ⊥ := by
      rw [hex0]
      exact ker_mul_all hepi0 hsrc0 _ _
    have hV1 : iS.im * (p.tgt * B).full ≤ (pS.src * (p.tgt * B)).full := by
      rw [hM]
      exact mul_le_mul_cut hSle le_rfl
    have hV2 : pS.src.full * j.im ≤ (pS.src * (p.tgt * B)).full := by
      rw [hM]
      exact mul_le_mul_cut le_rfl hUle
    have hstep := unit_quot_inf hmid0 hex0 hepi0 hsrc0 _ hkill hV1 hV2
    have hstep2 : p.tgt.full * (iS.im * (p.tgt * B).full ⊓ pS.src.full * j.im)
        ≤ p.tgt.full * (iS.im * j.im) := mul_le_mul_cut le_rfl hpur
    exact (hstep.trans hstep2).trans (le_of_eq (mul_assoc _ _ _).symm)
  · apply le_inf
    · exact mul_le_mul_cut le_rfl hUle
    · rw [Sheet.Rectangle.full_mul p.tgt pS.src]
      exact mul_le_mul_cut (mul_le_mul_cut le_rfl hSle) le_rfl

open Conjectures.Bsd.SeedC03 in
theorem key {C : Sheet} [C.Ab] [C.Tensor] [C.RightExact] [C.Rectangle] (K : C.Cut)
    (A B : C.Ob) (S U : C.Cut) (hS : S ≤ A.full) (hfl : (A.quot S).Flat)
    (hU : U ≤ (((1 : C.Ob).quot K) * B).full) :
    (((1 : C.Ob).quot K).full * S) * (((1 : C.Ob).quot K) * B).full ⊓
      (((1 : C.Ob).quot K) * A).full * U = (((1 : C.Ob).quot K).full * S) * U := by
  have a1 : ((1 : C.Ob).incl K).tgt = ((1 : C.Ob).proj K).src :=
    (Sheet.Reg.incl_tgt _ _ _).trans (Sheet.Coker.proj_src _ _ _).symm
  have a2 : ((1 : C.Ob).incl K).im = ((1 : C.Ob).proj K).ker :=
    (Sheet.Reg.incl_im _ _ _).trans (Sheet.Coker.proj_ker _ _ _).symm
  have a3 : ((1 : C.Ob).proj K).Epi := Sheet.Coker.proj_epi _ _ _
  have a4 : ((1 : C.Ob).proj K).src = 1 := Sheet.Coker.proj_src _ _ _
  have b1 : (A.incl S).tgt = (A.proj S).src :=
    (Sheet.Reg.incl_tgt _ _ _).trans (Sheet.Coker.proj_src _ _ _).symm
  have b2 : (A.incl S).im = (A.proj S).ker :=
    (Sheet.Reg.incl_im _ _ _).trans (Sheet.Coker.proj_ker _ _ _).symm
  have b3 : (A.proj S).Epi := Sheet.Coker.proj_epi _ _ _
  have c1 : ((((1 : C.Ob).quot K) * B).incl U).ker = ⊥ := Sheet.Reg.incl_mono _ _ _
  have c2 : ((((1 : C.Ob).quot K) * B).incl U).tgt = ((1 : C.Ob).proj K).tgt * B :=
    Sheet.Reg.incl_tgt _ _ _
  have h := key_core a1 a2 a3 a4 b1 b2 b3 hfl c1 B c2
  have e1 : (A.incl S).im = S := (Sheet.Reg.incl_im _ _ _).trans (inf_eq_left.mpr hS)
  have e2 : (A.proj S).src = A := Sheet.Coker.proj_src _ _ _
  have e3 : ((((1 : C.Ob).quot K) * B).incl U).im = U :=
    (Sheet.Reg.incl_im _ _ _).trans (inf_eq_left.mpr hU)
  rw [e1, e2, e3] at h
  exact h

end ClosureP02DomExchangeAux

theorem Conjectures.Bsd.ClosureP02DomExchange : (∀ (W : Conjectures.Bsd.SeedC03.Coh) [W.Strict] (v : W.Place) (A B : W.C.Ob) (X : W.G.Cut) (U : W.C.Cut) (h : ℝ), v.Dom A X → 0 ≤ h → W.Bundle B → U ≤ (v.red h B).full → (v.spec h A X * (v.red h B).full) ⊓ ((v.red h A).full * U) = v.spec h A X * U) := by
  intro W _ v A B X U h hdom hh hB hU
  rcases hdom.ok with hext | hreg
  · exact hext.exchange hh hdom.toHost hB hU
  · have hsat := ClosureP02DomExchangeAux.sat_spec hreg
    rw [v.spec_reg hh hreg]
    exact ClosureP02DomExchangeAux.key (W.incl (v.line (-h)) 1).im A B (W.sat A X) U
      hsat.1.le (Conjectures.Bsd.SeedC03.Coh.Bundle.flat hsat.1.bundle) hU
