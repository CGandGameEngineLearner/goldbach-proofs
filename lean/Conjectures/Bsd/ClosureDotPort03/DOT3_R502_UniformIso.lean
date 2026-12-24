import Conjectures.Bsd.ClosureDotPort03.DOT3_R501_DegreePressureIso

/-! Private actual forward iso uniform transfer for coherent map.
Original Hub/Compare/PressureIso.lean 04e57aed8c4d6fc31943560f71d316528f7c6d45.
Actual bundle_of_iso via kernel, total PP preserves iso, pulled penalty q.
Envelope F construction still absent; no StrongBuild conclusion. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem bundle_of_iso_R502 {W : Coh} {A B : W.C.Ob} (f : W.C.Arr)
    (hf : Sheet.Arr.On f A B) (iso : f.Iso) (ha : W.Bundle A) : W.Bundle B := by
  apply (W.bundle_iff B).mpr
  intro U u e
  have ut : U ≤ f.tgt.full := by rw [hf.tgt]; exact u
  have vA : f.comap U ≤ A.full := by rw [← hf.src]; exact Sheet.Arr.comap_le_full ..
  have vbot : W.η.cut (f.comap U) = ⊥ := by
    have hm : W.η.cut (f.comap U) = (W.η.arr f).comap (W.η.cut U) :=
      Sheet.Map.PP.comap (F:=W.η) f U (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) ut
    exact hm.trans ((congrArg (fun Z : W.G.Cut => (W.η.arr f).comap Z) e).trans (show (W.η.arr f).ker = ⊥ from eta_mono_R501 W f iso.1))
  have z := (W.bundle_iff A).mp ha vA vbot
  have eq := Sheet.Arr.Epi.map_comap iso.2 ut
  rw [z,Sheet.Arr.map_bot] at eq
  exact eq.symm

theorem totalPP_iso_R502 {C D : Sheet} (F : C.Map D) [F.Total] [F.PP]
    (f : C.Arr) (i : f.Iso) : (F.arr f).Iso := by
  constructor
  · change (F.arr f).ker = ⊥
    exact (ClosureP02DomChargeSpecAux.cut_ker F f).symm.trans ((congrArg (fun Z : C.Cut => F.cut Z) (show f.ker = ⊥ from i.1)).trans (ClosureP02DomChargeSpecAux.cut_bot F))
  · have hs : F.cut f.src.full = (F.arr f).src.full :=
      (show F.cut f.src.full = (F.ob f.src).full from Sheet.Map.PP.full (F:=F) f.src (Sheet.Map.Total.all _)).trans
        (congrArg (fun X : D.Ob => X.full) (F.src_arr f)).symm
    have ht : F.cut f.tgt.full = (F.arr f).tgt.full :=
      (show F.cut f.tgt.full = (F.ob f.tgt).full from Sheet.Map.PP.full (F:=F) f.tgt (Sheet.Map.Total.all _)).trans
        (congrArg (fun X : D.Ob => X.full) (F.tgt_arr f)).symm
    have hm : F.cut f.im = (F.arr f).map (F.cut f.src.full) :=
      Sheet.Map.PP.map (F:=F) f f.src.full (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) le_rfl
    have hi : F.cut f.im = (F.arr f).im := hm.trans (congrArg (fun Z : D.Cut => (F.arr f).map Z) hs)
    change (F.arr f).im = (F.arr f).tgt.full
    exact hi.symm.trans ((congrArg (fun Z : C.Cut => F.cut Z) (show f.im = f.tgt.full from i.2)).trans ht)

private theorem pens_ext_R502 {ι L : Type*} {p q : Pens ι L}
    (hw : p.w = q.w) (ht : p.tgt = q.tgt) : p = q := by
  cases p
  cases q
  cases hw
  cases ht
  rfl

def UniformAt_R502 {W V : Coh} [W.Strict] [V.Strict] (F : Coh.Map W V)
    (A : W.C.Ob) : Prop :=
  ∀ {n : ℕ} (p : Pens (Fin n) W.G.Cut) (t : ℝ), p.Nonneg →
    (∀ j, p.tgt j ≤ (W.η.ob A).full) →
    (V.D (F.c.ob A)).P (p.map F.g.cut) t = (W.D A).P p t

theorem uniform_forward_iso_R502 {W V : Coh} [W.Strict] [V.Strict]
    (F : Coh.Map W V) {B A : W.C.Ob} (f : W.C.Arr)
    (hf : Sheet.Arr.On f B A) (iso : f.Iso) (hb : W.Bundle B)
    (h : UniformAt_R502 F B) : UniformAt_R502 F A := by
  have ha := bundle_of_iso_R502 f hf iso hb
  intro n p t hp le
  let q := p.map (W.η.arr f).comap
  have qt (j : Fin n) : q.tgt j ≤ (W.η.arr f).src.full := Sheet.Arr.comap_le_full ..
  have qle (j : Fin n) : q.tgt j ≤ (W.η.ob B).full := by
    simpa only [W.η.src_arr,hf.src] using qt j
  have hq : q.Nonneg := hp
  have eqp : q.map (W.η.arr f).map = p := by
    refine pens_ext_R502 rfl (funext fun j => ?_)
    change (W.η.arr f).map ((W.η.arr f).comap (p.tgt j)) = p.tgt j
    apply Sheet.Arr.Epi.map_comap (eta_epi_R501 W f iso.2)
    rw [W.η.tgt_arr,hf.tgt]
    exact le j
  have eqt : (q.map F.g.cut).map (V.η.arr (F.c.arr f)).map = p.map F.g.cut := by
    rw [F.eta_arr]
    refine pens_ext_R502 rfl (funext fun j => ?_)
    change (F.g.arr (W.η.arr f)).map (F.g.cut (q.tgt j)) = F.g.cut (p.tgt j)
    have hm : F.g.cut ((W.η.arr f).map (q.tgt j)) = (F.g.arr (W.η.arr f)).map (F.g.cut (q.tgt j)) :=
      Sheet.Map.PP.map (F:=F.g) (W.η.arr f) (q.tgt j) (Sheet.Map.Total.all _) (Sheet.Map.Total.all _) (qt j)
    have ej := congrArg (fun r : Pens (Fin n) W.G.Cut => r.tgt j) eqp
    exact hm.symm.trans (congrArg F.g.cut ej)
  have hon : Sheet.Arr.On (F.c.arr f) (F.c.ob B) (F.c.ob A) :=
    ⟨by rw [F.c.src_arr,hf.src],by rw [F.c.tgt_arr,hf.tgt]⟩
  have eS := bundle_pressure_iso_R501 f hf iso hb ha q t
  have eT := bundle_pressure_iso_R501 (F.c.arr f) hon (totalPP_iso_R502 F.c f iso)
    (F.bundle hb) (F.bundle ha) (q.map F.g.cut) t
  rw [eqp] at eS
  rw [eqt] at eT
  exact eT.trans ((h q t hq qle).trans eS.symm)
end Dot3Private
