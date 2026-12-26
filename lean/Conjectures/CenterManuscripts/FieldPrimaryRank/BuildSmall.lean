import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildDisc

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Build

open Computable Polynomial

abbrev Data := (A × A) × (ℕ × ℕ) × PtCode × List PtCode × List A
abbrev Data.g (w : Data) := w.1.1
abbrev Data.a (w : Data) := w.1.2
abbrev Data.d (w : Data) := w.2.1.1
abbrev Data.s (w : Data) := w.2.1.2
abbrev Data.r (w : Data) := w.2.2.1
abbrev Data.ps (w : Data) := w.2.2.2.1
abbrev Data.mu (w : Data) := w.2.2.2.2

def translate (g x : A) (t : Input) : Input :=
  (g, subA x t.2.1,subA x t.2.2.1,subA x t.2.2.2.1,subA x t.2.2.2.2.1,subA x t.2.2.2.2.2)

def baseCheck (T : Ops) (l g x : A) :=
  T.legal g && T.integral g gen && eqA g (subA x l) []

def small (T : Ops) (t : Input) (m : ℕ) (w : Data) :=
  let s := translate w.g w.a t
  baseCheck T t.1 w.g w.a &&
  discCheck T w.g w.d &&
  table T w.g (unity m) w.mu &&
  auxiliaryCheck T s w.r m &&
  checkPoints T s m w.ps &&
  denom T w.g (needed T s w.r w.ps) w.s

section
variable {X : Type} [Primcodable X]
lemma translateC {g x : X → A} {t : X → Input}
    (hg : Computable g) (hx : Computable x) (ht : Computable t) :
    Computable fun u => translate (g u) (x u) (t u) := by
  have c := snd.comp ht
  have a := snd.comp c
  have b := snd.comp a
  have d := snd.comp b
  exact hg.pair ((subAC.comp hx (fst.comp c)).pair ((subAC.comp hx (fst.comp a)).pair
    ((subAC.comp hx (fst.comp b)).pair
      ((subAC.comp hx (fst.comp d)).pair (subAC.comp hx (snd.comp d))))))

lemma baseCheckC (T : Ops) {l g x : X → A} (hl : Computable l)
    (hg : Computable g) (hx : Computable x) :
    Computable fun u => baseCheck T (l u) (g u) (x u) := by
  have h := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (T.legalC.comp hg) (T.integralC.comp hg (const gen)))
    (eqAC.comp (hg.pair ((subAC.comp hx hl).pair (const []))))

  refine h.of_eq ?_
  intro x;simp only [baseCheck]

lemma smallC (T : Ops) {t : X → Input} {m : X → ℕ} {w : X → Data}
    (ht : Computable t) (hm : Computable m) (hw : Computable w) :
    Computable fun u => small T (t u) (m u) (w u) := by
  have g := fst.comp (fst.comp hw)
  have a := snd.comp (fst.comp hw)
  have d := fst.comp (snd.comp hw)
  have rr := snd.comp (snd.comp hw)
  have r := fst.comp rr
  have ps := fst.comp (snd.comp rr)
  have mu := snd.comp (snd.comp rr)
  have s := translateC g a ht
  have e := Primrec.and.to_comp
  have v := e.comp (baseCheckC T (fst.comp ht) g a) ((discC T).comp g (fst.comp d))
  have u := e.comp (e.comp v (tableC T g (unityC.comp hm) mu)) (auxiliaryC T s r hm)
  have h := e.comp (e.comp u (checkPointsC T s hm ps))
    (denomC T g (neededC T s r ps) (snd.comp d))
  refine h.of_eq ?_
  intro x; simp only [small,Data.g,Data.a,Data.d,Data.s,Data.r,Data.ps,Data.mu]
end

variable {K : Type} [Field K] [NumberField K] {a : K} {l g x : A}
    {M : IntermediateField K (L K)} [NumberField M] {μ : M} {T : Ops} {m : ℕ}

lemma val_compat {F J : Type} [Field F] [NumberField F] [Field J] [NumberField J]
    (ψ : F →+* J) (b : F) (u : A) : ψ (val b u) = val (ψ b) u :=
  RankPlane.val_map ψ b u

lemma val_curve (hx : val μ x = algebraMap K M a) (g b c d e f : A) :
    curve (val μ) (translate g x (l,b,c,d,e,f)) =
      (elliptic a b c d e f).toAffine.baseChange M := by
  simp only [curve,translate,val_subA,hx,← val_compat];rfl

lemma read_curve (hx : val μ x = algebraMap K M a) (g b c d e f : A) :
    curve (readH μ) (translate g x (l,b,c,d,e,f)) =
      (elliptic a b c d e f).toAffine.baseChange (L K) := by
  have h (u : A) : readH μ (subA x u) = algebraMap K (L K) (val a u) := by
    rw [readH,val_subA,hx,← val_compat];rfl
  simp only [curve,translate,h];rfl

lemma base_complete (T : Ops) (ha : valid a l) (hb : valid μ g) (hi : IsIntegral ℤ μ)
    (hx : val μ x = algebraMap K M a) : baseCheck T l g x = true := by
  simp only [baseCheck,Bool.and_eq_true,T.legal_iff,T.integral_iff μ hb,val_gen,
    eqA_iff μ hb.1,val_subA,hx,← val_compat,val_nil]
  refine ⟨⟨RankPlane.legal_of hb,hi⟩,?_⟩
  rw [val,← ha.1,minpoly.aeval,map_zero]

lemma base_sound {F : Type} [Field F] [NumberField F] {y : F} (hb : valid y g)
    (h : baseCheck T l g x = true) : IsIntegral ℤ y ∧ val (val y x) l = 0 := by
  simp only [baseCheck,Bool.and_eq_true,T.integral_iff y hb,val_gen,
    eqA_iff y hb.1,val_subA,val_nil] at h
  exact ⟨h.1.2,h.2⟩

lemma monic_unity (hm : 2 ≤ m) : (pol (unity m)).Monic := by
  rw [pol_unity];exact monic_X_pow_sub_C _ (by omega)

omit [NumberField M] in
lemma holds_unity (hm : 2 ≤ m) : Holds M (unity m) ↔ ∀ x : L K, x^m = 1 → x ∈ M := by
  constructor
  · intro h x hx
    exact h x (mem_aroots.mpr ⟨(monic_unity hm).ne_zero,by simp [pol_unity,hx]⟩)
  intro h x hx
  apply h x
  simpa [pol_unity,sub_eq_zero] using (mem_aroots.mp hx).2

end Build

end
end PRank
