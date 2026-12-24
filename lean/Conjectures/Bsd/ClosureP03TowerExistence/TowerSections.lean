import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.RankInputs

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Tower/Build/Subst.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space

abbrev Ax (E : Curve) := E.powX KB color

variable {E : Curve} {D D' : ℕ} {P Q B : QMat ℕ ℕ}

private def shift (p : Compatible (Ax E)) {n : ℕ} (hn : 0 < n)
    {f : Ax E ⟶ Ax E} (hf : f.Additive) : Compatible (Ax E) where
  get D hD := (p.get (D*n) (Nat.mul_pos hD hn)).map hf
  compatible := by
    intro D m hD hm
    rw [p.compatible (Nat.mul_pos hD hn) hm, Framed.map_map, Framed.map_map]
    have e : D * n * m = D * m * n := mul_right_comm ..
    have e' : p.get _ (Nat.mul_pos (Nat.mul_pos hD hn) hm) =
        p.get _ (Nat.mul_pos (Nat.mul_pos hD hm) hn) := by congr 1
    rw [e']
    apply Framed.map_congr
    rw [hf.nsmul_comp, Hom.comp_nsmul, Category.id_comp, Category.comp_id]

lemma clears (hP : P.Allowed) : ∃ n : ℕ, 0 < n ∧ (n • P).Integral True color color :=
  (divFilter.eventually_pos.and hP.eventually_integral).exists

def subPoint (hP : P.Allowed) (p : Compatible (Ax E)) : Compatible (Ax E) :=
  shift p (clears hP).choose_spec.1 (E.lin_additive kbI color color ((clears hP).choose • P))

lemma subPoint_get (hP : P.Allowed) (p : Compatible (Ax E)) (hD : 0 < D) (hD' : 0 < D')
    (hB : B.Integral True color color) (e : D' • P = D • B) :
    (subPoint hP p).get D hD = (p.get D' hD').map (E.lin_additive kbI color color B) := by
  let n := (clears hP).choose
  have hn : 0 < n := (clears hP).choose_spec.1
  have hA : (n • P).Integral True color color := (clears hP).choose_spec.2
  change (p.get (D*n) (Nat.mul_pos hD hn)).map (E.lin_additive kbI color color (n • P)) = _
  have e' : p.get _ (Nat.mul_pos hD' (Nat.mul_pos hD hn)) =
      p.get _ (Nat.mul_pos (Nat.mul_pos hD hn) hD') := by congr 1; exact mul_comm ..
  rw [p.compatible (Nat.mul_pos hD hn) hD', p.compatible hD' (Nat.mul_pos hD hn), e',
    Framed.map_map, Framed.map_map]
  apply Framed.map_congr
  rw [(E.lin_additive ..).nsmul_comp, (E.lin_additive ..).nsmul_comp,
    Category.id_comp, Category.id_comp, ← E.lin_nsmul kbI hA, ← E.lin_nsmul kbI hB,
    smul_comm D' n, e, mul_comm D n, mul_smul]

lemma subPoint_comp (hP : P.Allowed) (hQ : Q.Allowed) (p : Compatible (Ax E)) :
    subPoint hP (subPoint hQ p) = subPoint (hP.mul hQ) p := by
  obtain ⟨n,hn,hA⟩ := clears hP
  obtain ⟨m,hm,hB⟩ := clears hQ
  apply Compatible.ext
  intro D hD
  have h := Nat.mul_pos (Nat.mul_pos hD hn) hm
  have e : (D * n * m) • (P * Q) = D • ((n • P) * (m • Q)) := by
    rw [mul_smul, mul_smul, smul_mul_assoc, mul_smul_comm]
  rw [subPoint_get hP _ _ (Nat.mul_pos hD hn) hA (mul_smul ..),
    subPoint_get hQ _ _ h hB (mul_smul ..), Framed.map_map,
    subPoint_get (hP.mul hQ) _ _ h (hA.mul hB) e]
  exact Framed.map_congr _ (E.lin_mul kbI hA hB).symm

def pre (hP : P.Allowed) : Large (Ax E) →ₐ[KB] Large (Ax E) :=
  AlgHom.pi fun p => Pi.evalAlgHom _ _ (subPoint hP p)

lemma pre_apply (hP : P.Allowed) (s : Large (Ax E)) (p : Compatible (Ax E)) :
    pre hP s p = s (subPoint hP p) := by rfl

lemma pre_comp (hP : P.Allowed) (hQ : Q.Allowed) (s : Large (Ax E)) :
    pre hQ (pre hP s) = pre (hP.mul hQ) s := by
  funext p
  rw [pre_apply, pre_apply, pre_apply, subPoint_comp]

lemma pre_emb (hP : P.Allowed) (hD : 0 < D) (hD' : 0 < D')
    (hB : B.Integral True color color) (e : D' • P = D • B)
    (L : Line (Ax E)) (s : (Ax E).Fn) :
    pre hP (emb D L s) = emb D' (L.pull (E.lin kbI color color B))
      ((E.lin kbI color color B).comap s) := by
  funext p
  rw [pre_apply, emb_apply hD, emb_apply hD', subPoint_get _ _ _ hD' hB e, Framed.eval_map]

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/Sections.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open AG AG.Space

variable {E : Curve} {D : ℕ} [UnaryCover]

private lemma div_curve (E : Curve) (hD : 0 < D) (x : E.X KB (.self KB)) :
    ∃ y : E.X KB (.self KB), D • y = x := by
  obtain ⟨x,rfl⟩ := (E.project KB).surjective x
  obtain ⟨y,rfl⟩ := E.nsmul_surjective_algClosed KB hD.ne' x
  exact ⟨_, (map_nsmul (E.project KB) _ _).symm⟩

lemma ax_through (hD : 0 < D) (x : Ax E (.self KB)) :
    ∃ p : Compatible (Ax E), (p.get D hD).val = x := by
  refine compatible_through ?_ hD x
  intro n hn z
  choose y hy using fun i => div_curve _ hn (z i)
  exact ⟨y, funext hy⟩

lemma compatible_nonempty (E : Curve) : Nonempty (Compatible (Ax E)) :=
  (ax_through Nat.one_pos 0).nonempty

lemma emb_inj (hD : 0 < D) (L : Line (Ax E)) : Set.InjOn (emb D L) L.sects := by
  intro s hs t ht e
  apply UnaryAux.Detect.line (UnaryAux.detect_pi KB (fun i => (color i).curve E)) hs ht
  intro x
  obtain ⟨p,rfl⟩ := ax_through hD x
  have := congrFun e p
  rw [emb_apply hD, emb_apply hD, Framed.eval_apply, Framed.eval_apply] at this
  exact (div_left_inj' (Framed.basis_ne_zero _ _)).mp this

omit [UnaryCover] in

private lemma emb_ne (hD : 0 < D) (L : Line (Ax E)) (s : (Ax E).Fn) (p : Compatible (Ax E)) :
    emb D L s p ≠ 0 ↔ s (p.get D hD).val ≠ 0 := by
  rw [emb_apply hD, Framed.eval_apply, div_ne_zero_iff]
  exact and_iff_left (Framed.basis_ne_zero _ _)

lemma emb_bpf (hD : 0 < D) {L M : Line (Ax E)} {s t : (Ax E).Fn}
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    (∀ p, emb D L s p ≠ 0 ∨ emb D M t p ≠ 0) ↔ AG.Bpf s t := by
  rw [bpf_iff_point hs ht]
  simp only [emb_ne hD]
  constructor
  · intro h x
    obtain ⟨p,rfl⟩ := ax_through hD x
    exact fun e => (h p).resolve_left (not_not.mpr e)
  · intro h p
    exact or_iff_not_imp_left.mpr fun e => h _ (not_not.mp e)

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/Represent.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space

variable {E : Curve} {L : Line (Ax E)} {W : HMat ℕ} {D : ℕ} {s : (Ax E).Fn}

def gen (E : Curve) : Set (Large (Ax E)) :=
  {a | ∃ D > 0, ∃ L W, E.StrictWidth kbI color L W ∧ ∃ s ∈ L.sects, emb D L s = a}

def total (E : Curve) : Subalgebra KB (Large (Ax E)) :=
  Algebra.adjoin KB (gen E)

lemma emb_total (hD : 0 < D) (h : E.StrictWidth kbI color L W)
    (hs : s ∈ L.sects) : emb D L s ∈ total E :=
  Algebra.subset_adjoin ⟨D,hD,L,W,h,s,hs,rfl⟩

lemma pre_total [CubeLaw] {P : QMat ℕ ℕ} (hP : P.Allowed) :
    total E ≤ (total E).comap (pre hP) := by
  apply Algebra.adjoin_le
  rintro _ ⟨D,hD,L,W,h,s,hs,rfl⟩
  change pre hP (emb D L s) ∈ total E
  obtain ⟨n,hn,hB⟩ := clears hP
  rw [pre_emb hP hD (Nat.mul_pos hD hn) hB (mul_smul ..)]
  exact emb_total (Nat.mul_pos hD hn) (h.pull hB) (L.comap_mem _ hs)

lemma emb_double (hD : 0 < D) (h : E.StrictWidth kbI color L W)
    (hs : s ∈ L.sects) :
    let M := E.width kbI color ((4:ℕ) • W)
    ∃ t ∈ M.sects, emb (D*2) M t = emb D L s := by
  exact ⟨_, h.ready.cpull_mem hs,
    (emb_canon (Nat.mul_pos hD (by decide)) h.ready _).trans (emb_transition hD (by decide) L s)⟩

/- Countability adapted from OAI/NumberTheory/RankCircuits/XL/North/Sky.lean -/
open Cardinal in
local instance : Countable KB := mk_le_aleph0_iff.mp <| by
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ KB

lemma gen_countable [Curve.WidthRank] (E : Curve) : (gen E).Countable := by
  let lines := fun W => E.width kbI color W
  have hc₀ (W) : Countable (lines W).sects := by
    have : Module.Finite KB (lines W).sects := Curve.WidthRank.finite ..
    exact (Module.finBasis KB (lines W).sects).equivFun.injective.countable
  have hc (D : ℕ) (V : {W : HMat ℕ // W.Allowed}) :=
    Set.countable_range (fun t : (lines V).sects => emb D (lines V) t)
  apply (Set.countable_iUnion (fun D => Set.countable_iUnion (hc D))).mono
  rintro _ ⟨D,hD,L,W,h,s,hs,rfl⟩
  obtain ⟨t,ht,e⟩ := emb_double hD h hs
  exact Set.mem_iUnion₂.mpr ⟨D*2,⟨_,(h.integral.nsmul 4).coeff⟩,⟨t,ht⟩,e⟩

private lemma adjoin_countable {A : Type*} [CommRing A] [Algebra KB A] {s : Set A}
    (hs : s.Countable) : Countable (Algebra.adjoin KB s) := by
  have := hs.to_subtype
  have : Countable (MvPolynomial s KB) :=
    AddMonoidAlgebra.coeff_injective.countable
  have h := Algebra.adjoin_range_eq_range_aeval KB (Subtype.val : s → A)
  rw [Subtype.range_val] at h
  rw [h]
  exact (Set.countable_range _).to_subtype

lemma total_countable [Curve.WidthRank] (E : Curve) : Countable (total E) :=
  adjoin_countable (gen_countable E)

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/Seeds.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space Filter

abbrev Valid (D : ℕ) (W : HMat ℕ) : Prop :=
  0 < D ∧ (D ^ 2 • W).Standard True color

class Seeds (T : Tower) [T.CoreBridge] : Prop where
  valid {D W s} : s ∈ T.level D W → s ≠ 0 → Valid D W
  mem {W s} : s ∈ T.H W ↔ ∀ᶠ D in divFilter, s ∈ T.level D W
  pts_ext {s t : T.A} : (∀ p ∈ T.pts, p s = p t) → s = t
  pull_pts {P : QMat ℕ ℕ} {p} : P.Allowed → p ∈ T.pts → p.comp (T.pull P) ∈ T.pts
  pull_pull {P Q : QMat ℕ ℕ} (hQ : Q.Allowed) (hP : P.Allowed) (s) :
    T.pull Q (T.pull P s) = T.pull (P * Q) s
  sx (i) : T.sx i = T.ofLevel 1 ((2:ℕ) • HMat.diagId {i})
    ((T.E.axis KB color i).comap ((T.curve i).sx KB))
  sy (i) : T.sy i = T.ofLevel 1 ((3:ℕ) • HMat.diagId {i})
    ((T.E.axis KB color i).comap ((T.curve i).sy KB))
  sz (i) : T.sz i = T.ofLevel 1 (HMat.diagId {i})
    ((T.E.axis KB color i).comap ((T.curve i).sz KB))

variable {D n : ℕ} {W : HMat ℕ}

lemma scale (D n : ℕ) (W : HMat ℕ) :
    (D*n)^2 • W = n^2 • D^2 • W := by
  rw [mul_comm, mul_pow, mul_smul]

lemma Valid.up (h : Valid D W) (hn : 0 < n) : Valid (D*n) W :=
  ⟨Nat.mul_pos h.1 hn, by rw [scale]; exact h.2.nsmul _⟩

lemma Valid.allowed (h : Valid D W) : W.Allowed :=
  h.2.coeff (pow_pos h.1 _)

lemma eventually_valid (h : W.Allowed) : ∀ᶠ D in divFilter, Valid D W :=
  (divFilter.eventually_pos.and h.eventually_doubled_sq).mono fun _ hd => ⟨hd.1, hd.2.standard⟩

end Construction

open CategoryTheory AG AG.Space

variable {T : Tower} {L M : Line T.X}

lemma Strict.zero : T.Strict 0 := ⟨_, .zero⟩

lemma Strict.add (h : T.Strict L) (k : T.Strict M) : T.Strict (L + M) :=
  h.elim fun _ h => k.elim fun _ k => ⟨_, h.add k⟩

lemma Strict.ready (h : T.Strict L) (k : T.Strict M) (e : L.pic = M.pic) :
    (M-L).Ready 0 :=
  h.elim fun _ h => k.elim fun _ k =>
    Line.ready_sub.mpr ⟨h.rigidified.trans k.rigidified.symm, e⟩

lemma Strict.pull [CubeLaw] {B : QMat ℕ ℕ} (h : T.Strict L)
    (hB : B.Integral True color color) :
    T.Strict (L.pull (T.E.lin kbI color color B)) :=
  h.elim fun _ h => ⟨_, h.pull hB⟩

lemma Strict.pull_nsmul [CubeLaw] (h : T.Strict L) (n : ℕ) :
    T.Strict (L.pull (n • 𝟙 T.X)) :=
  h.elim fun _ h => ⟨_, h.pull_nsmul n⟩

end Conjectures.Bsd.SeedEcTower.Tower

end


/- Adapted from EC/Tower/Build/Raw.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space Filter

structure Raw (T : Tower) where
  view : T.A →ₐ[KB] Large T.X
  inj : Function.Injective view
  pts : T.pts = Set.range fun p => (Pi.evalAlgHom KB _ p).comp view
  pre_eq {P : QMat ℕ ℕ} (h : P.Allowed) (s : T.A) :
    view (T.pull P s) = pre h (view s)
  send : ℕ → Line T.X → T.X.Fn →ₗ[KB] T.A
  send_eq {D L} {s : T.X.Fn} : 0 < D → T.Strict L → s ∈ L.sects →
    view (send D L s) = emb D L s
  send_repr (D L s) : ∃ t ∈ L.sects, send D L t = send D L s
  level_eq {D W} : Valid D W → T.level D W = (send D (T.levelLine D W)).range
  level_bot {D W} : ¬ Valid D W → T.level D W = ⊥
  mem {W s} : s ∈ T.H W ↔ ∀ᶠ D in divFilter, s ∈ T.level D W
  sx (i) : T.sx i = send 1 (T.levelLine 1 ((2:ℕ) • HMat.diagId {i}))
    ((T.E.axis KB color i).comap ((T.curve i).sx KB))
  sy (i) : T.sy i = send 1 (T.levelLine 1 ((3:ℕ) • HMat.diagId {i}))
    ((T.E.axis KB color i).comap ((T.curve i).sy KB))
  sz (i) : T.sz i = send 1 (T.levelLine 1 (HMat.diagId {i}))
    ((T.E.axis KB color i).comap ((T.curve i).sz KB))

variable {E : Curve} {A : Type} [CommRing A] [Algebra KB A] (e : A ≃ₐ[KB] total E)

private def view : A →ₐ[KB] Large (Ax E) := (total E).val.comp e

private lemma view_inj : Function.Injective (view e) :=
  Subtype.val_injective.comp e.injective

private def send' (D : ℕ) (L : Line (Ax E)) : (Ax E).Fn →ₗ[KB] A :=
  (view e).toLinearMap.leftInverse ∘ₗ emb D L

private def send (D : ℕ) (L : Line (Ax E)) : (Ax E).Fn →ₗ[KB] A :=
  send' e D L ∘ₗ (L.sects.restrictScalars KB).subtype ∘ₗ (L.sects.restrictScalars KB).subtype.leftInverse

private lemma send_apply {D : ℕ} {L : Line (Ax E)} {s : (Ax E).Fn} (hs : s ∈ L.sects) :
    send e D L s = send' e D L s := by
  have h := LinearMap.leftInverse_apply_of_inj (L.sects.restrictScalars KB).ker_subtype ⟨s,hs⟩
  exact congrArg (fun v : L.sects => send' e D L v.val) h

private lemma view_send {D : ℕ} {L : Line (Ax E)} {W : HMat ℕ} {s : (Ax E).Fn}
    (hD : 0 < D) (h : E.StrictWidth kbI color L W) (hs : s ∈ L.sects) :
    view e (send e D L s) = emb D L s := by
  obtain ⟨y,hy⟩ := e.surjective ⟨_, emb_total hD h hs⟩
  have eq : (view e).toLinearMap y = emb D L s := congrArg Subtype.val hy
  rw [send_apply e hs, send', LinearMap.comp_apply, ← eq,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (view_inj e))]
  rfl

private abbrev atWidth (D : ℕ) (W : HMat ℕ) :=
  send e D (E.width kbI color (D ^ 2 • W))

open scoped Classical in

private def lvl (D : ℕ) (W : HMat ℕ) : Submodule KB A :=
  if Valid D W then (atWidth e D W).range else ⊥

private def ev (W : HMat ℕ) : Submodule KB A := by
  refine { carrier := {s | ∀ᶠ D in divFilter, s ∈ lvl e D W}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }
  · intro s t hs ht
    change ∀ᶠ D in divFilter, s ∈ lvl e D W at hs
    change ∀ᶠ D in divFilter, t ∈ lvl e D W at ht
    change ∀ᶠ D in divFilter, s + t ∈ lvl e D W
    exact (hs.and ht).mono fun D h => (lvl e D W).add_mem h.1 h.2
  · change ∀ᶠ D in divFilter, 0 ∈ lvl e D W
    exact Eventually.of_forall fun D => (lvl e D W).zero_mem
  · intro c s hs
    change ∀ᶠ D in divFilter, s ∈ lvl e D W at hs
    change ∀ᶠ D in divFilter, c • s ∈ lvl e D W
    exact hs.mono fun D h => (lvl e D W).smul_mem c h

variable [CubeLaw]

open scoped Classical in

private def pull (P : QMat ℕ ℕ) : A →ₐ[KB] A :=
  if h : P.Allowed then
    e.symm.toAlgHom.comp (((pre h).comp (view e)).codRestrict (total E)
      (fun s => pre_total h (e s).property))
  else AlgHom.id _ _

private lemma view_pull {P : QMat ℕ ℕ} (h : P.Allowed) (s : A) :
    view e (pull e P s) = pre h (view e s) := by
  rw [pull, dite_eq_left h]
  exact congrArg Subtype.val
    (e.apply_symm_apply ⟨pre h (view e s), pre_total h (e s).property⟩)

variable [Nontrivial A] [Countable A]

private def model : Tower where
  E := E
  A := A
  H := ev e
  level := lvl e
  pull := pull e
  pts := Set.range fun p => (Pi.evalAlgHom KB _ p).comp (view e)
  sx i := atWidth e 1 ((2:ℕ) • HMat.diagId {i})
    ((E.axis KB color i).comap (((color i).curve E).sx KB))
  sy i := atWidth e 1 ((3:ℕ) • HMat.diagId {i})
    ((E.axis KB color i).comap (((color i).curve E).sy KB))
  sz i := atWidth e 1 (HMat.diagId {i})
    ((E.axis KB color i).comap (((color i).curve E).sz KB))

private def raw : Raw (model e) where
  view := view e
  inj := view_inj e
  pts := rfl
  pre_eq := view_pull e
  send := send e
  send_eq := by
    rintro D L s hD ⟨W,h⟩ hs
    exact view_send e hD h hs
  send_repr D L s :=
    let t := (L.sects.restrictScalars KB).subtype.leftInverse s
    ⟨t,t.property,send_apply e t.property⟩
  level_eq h := ite_eq_left h
  level_bot h := ite_eq_right h
  mem := Iff.rfl
  sx _ := rfl
  sy _ := rfl
  sz _ := rfl

lemma exists_raw [UnaryCover] [Curve.WidthRank] (E : Curve) :
    ∃ T : Tower, T.E = E ∧ Nonempty (Raw T) := by
  have := compatible_nonempty E
  have := total_countable E
  let e := Shrink.algEquiv.{0} KB (total E)
  have := e.injective.countable
  have := e.symm.injective.nontrivial
  exact ⟨model e,rfl,⟨raw e⟩⟩

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/Core.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction.Raw

open CategoryTheory AG AG.Space Filter

variable {T : Tower} (R : Raw T) {D D' n : ℕ} {W : HMat ℕ} {L M : Line T.X}
  {s t : T.X.Fn}

private lemma one (hD : 0 < D) : R.send D 0 1 = 1 := by
  apply R.inj
  rw [R.send_eq hD .zero Line.one_mem, map_one R.view, emb_one hD]

private lemma mul (hD : 0 < D) (hL : T.Strict L) (hM : T.Strict M)
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    R.send D (L + M) (s*t) = R.send D L s * R.send D M t := by
  apply R.inj
  rw [R.send_eq hD (hL.add hM) (Line.mul_mem hs ht), map_mul R.view, R.send_eq hD hL hs,
    R.send_eq hD hM ht, emb_mul hD]

private lemma canon (hD : 0 < D) (hL : T.Strict L) (hM : T.Strict M)
    (e : L.pic = M.pic) (hs : s ∈ L.sects) :
    R.send D M ((M-L).canon 0 * s) = R.send D L s := by
  have h := hL.ready hM e
  have ht := Line.mul_mem h.rigid.mem hs
  rw [sub_add_cancel] at ht
  apply R.inj
  rw [R.send_eq hD hM ht, R.send_eq hD hL hs, emb_canon hD h]

private lemma send_inj [UnaryCover] (hD : 0 < D) (hL : T.Strict L) :
    Set.InjOn (R.send D L) L.sects := by
  intro s hs t ht e
  apply emb_inj hD L hs ht
  rw [← R.send_eq hD hL hs, ← R.send_eq hD hL ht, e]

private lemma bpf [UnaryCover] (hD : 0 < D) (hL : T.Strict L) (hM : T.Strict M)
    (hs : s ∈ L.sects) (ht : t ∈ M.sects) :
    T.Bpf (R.send D L s) (R.send D M t) ↔ AG.Bpf s t := by
  rw [Tower.Bpf, R.pts, Set.forall_mem_range, ← emb_bpf hD hs ht, ← R.send_eq hD hL hs,
    ← R.send_eq hD hM ht]
  rfl

variable [CubeLaw]

private lemma transition (hD : 0 < D) (hn : 0 < n) (hL : T.Strict L)
    (hs : s ∈ L.sects) :
    R.send (D*n) (L.pull (n • 𝟙 T.X)) (Hom.comap (n • 𝟙 T.X) s) = R.send D L s := by
  apply R.inj
  rw [R.send_eq (Nat.mul_pos hD hn) (hL.pull_nsmul n) (L.comap_mem _ hs),
    R.send_eq hD hL hs, emb_transition hD hn]

private lemma pull {P B : QMat ℕ ℕ} (hD : 0 < D) (hD' : 0 < D') (hL : T.Strict L)
    (hB : B.Integral True color color) (e : D' • P = D • B) (hs : s ∈ L.sects) :
    T.pull P (R.send D L s) =
      R.send D' (L.pull (T.E.lin kbI color color B)) ((T.E.lin kbI color color B).comap s) := by
  have hP : P.Allowed := by
    have h := (hB.coeff.nsmul D).rat_smul (D':ℚ)⁻¹
    rwa [← e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul] at h
  apply R.inj
  rw [R.pre_eq hP, R.send_eq hD hL hs, R.send_eq hD' (hL.pull hB) (L.comap_mem _ hs),
    pre_emb hP hD hD' hB e]

private lemma valid_strict (T : Tower) (h : Valid D W) : T.Strict (T.levelLine D W) :=
  ⟨_, T.E.strictWidth kbI h.2⟩

private lemma send_at (hD : 0 < D) (hL : T.E.StrictWidth kbI color L (D^2 • W))
    (v : Valid (D*n) W) (he : 2 ∣ n) (hs : s ∈ L.sects) :
    R.send D L s ∈ T.level (D*n) W := by
  have hn : 0 < n := Nat.pos_of_mul_pos_left v.1
  have hp := (Line.ready_sub.mp (hL.ready_nsmul he)).2
  rw [← scale] at hp
  rw [R.level_eq v, ← R.transition hD hn ⟨_,hL⟩ hs]
  exact ⟨_, R.canon v.1 ⟨_,hL.pull_nsmul n⟩ (valid_strict T v) hp (L.comap_mem _ hs)⟩

private lemma send_mem (hD : 0 < D) (hL : T.E.StrictWidth kbI color L (D^2 • W)) (s) :
    R.send D L s ∈ T.H W := by
  have hW : W.Allowed := HMat.graded_of_nsmul (pow_pos hD 2) hL.integral.coeff
  obtain ⟨t,ht,e⟩ := R.send_repr D L s
  rw [← e, R.mem]
  refine ((divFilter.eventually_dvd (Nat.mul_pos hD (by decide : 0 < 2))).and
    (eventually_valid hW)).mono ?_
  rintro _ ⟨⟨m,rfl⟩,v⟩
  rw [mul_assoc] at v ⊢
  exact R.send_at hD hL v (dvd_mul_right ..) ht

private abbrev incl (T : Tower) (D : ℕ) (W : HMat ℕ) :=
  ((T.levelLine D W).sects.restrictScalars KB).subtype

private def inverse (D : ℕ) (W : HMat ℕ) : T.A →ₗ[KB] T.X.Fn :=
  incl T D W ∘ₗ (R.send D (T.levelLine D W) ∘ₗ incl T D W).leftInverse

omit [CubeLaw] in

private lemma inverse_mem (D W a) : R.inverse D W a ∈ (T.levelLine D W).sects := by
  rw [inverse, LinearMap.comp_apply]
  exact Subtype.property _

variable [UnaryCover]

private lemma inverse_send (h : Valid D W) (hs : s ∈ (T.levelLine D W).sects) :
    R.inverse D W (R.send D (T.levelLine D W) s) = s := by
  have hi : Function.Injective (R.send D (T.levelLine D W) ∘ₗ incl T D W) :=
    fun x y e => Subtype.ext (R.send_inj h.1 (valid_strict T h) x.property y.property e)
  exact congrArg Subtype.val
    (LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) ⟨s,hs⟩)

private lemma send_inverse {a} (ha : a ∈ T.level D W) :
    R.send D (T.levelLine D W) (R.inverse D W a) = a := by
  by_cases h : Valid D W
  · rw [R.level_eq h] at ha
    obtain ⟨s,rfl⟩ := ha
    obtain ⟨t,ht,e⟩ := R.send_repr D (T.levelLine D W) s
    rw [← e, R.inverse_send h ht]
  · rw [R.level_bot h, Submodule.mem_bot] at ha
    rw [ha, map_zero, map_zero]

private abbrev core : T.CoreBridge where
  ofSection := R.send
  ofSection_mem := R.send_mem
  ofSection_inj := R.send_inj
  ofSection_one := R.one
  ofSection_mul := R.mul
  ofSection_bpf := R.bpf
  ofSection_canon := R.canon
  ofSection_transition := R.transition
  pull_ofSection := R.pull
  levelLine_strictWidth := T.E.strictWidth kbI
  levelLine_zero _ := by rw [Tower.levelLine, smul_zero, Curve.width_zero]
  levelLine_add _ h := by unfold Tower.levelLine; rw [smul_add, T.E.width_add kbI h]
  levelSection := R.inverse
  levelSection_mem := R.inverse_mem
  ofSection_level_mem hD h s := by rw [R.level_eq ⟨hD,h⟩]; exact ⟨s,rfl⟩
  levelSection_ofSection hD h := R.inverse_send ⟨hD,h⟩
  ofSection_levelSection := R.send_inverse

private lemma seeds : @Seeds T R.core :=
  let := R.core
  {
    valid hs hn := by
      by_contra h
      rw [R.level_bot h, Submodule.mem_bot] at hs
      exact hn hs
    mem := R.mem
    pts_ext h := R.inj <| by
      rw [R.pts, Set.forall_mem_range] at h
      exact funext h
    pull_pts hP hp := by
      rw [R.pts] at hp ⊢
      obtain ⟨p,rfl⟩ := hp
      refine ⟨subPoint hP p, AlgHom.ext fun s => ?_⟩
      exact ((congrFun (R.pre_eq hP s) p).trans (pre_apply ..)).symm
    pull_pull hQ hP s := R.inj <| by
      rw [R.pre_eq hQ, R.pre_eq hP, R.pre_eq (hP.mul hQ), pre_comp]
    sx := R.sx
    sy := R.sy
    sz := R.sz }

lemma exists_seeds [Curve.WidthRank] (E : Curve) :
    ∃ T : Tower, T.E = E ∧ ∃ c : T.CoreBridge, @Seeds T c := by
  obtain ⟨T,hE,⟨r⟩⟩ := exists_raw E
  exact ⟨T,hE,r.core,r.seeds⟩

end Conjectures.Bsd.SeedEcTower.Tower.Construction.Raw

end

end


/- Adapted from EC/Tower/Build/Levels.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space Filter

variable {T : Tower} [T.CoreBridge] {D D' n : ℕ} {W V : HMat ℕ} {a b : T.A}

lemma realize (h : Valid D W) {s : T.X.Fn} (hs : s ∈ (T.levelLine D W).sects)
    (e : T.ofLevel D W s = a) :
    a ∈ T.level D W ∧ T.levelSection D W a = s := by
  cases e
  exact ⟨T.ofLevel_mem h.1 h.2 _, T.levelSection_ofLevel h.1 h.2 hs⟩

lemma realize_canon (h : Valid D W) {L : Line T.X} (hL : T.Strict L)
    (r : (T.levelLine D W - L).Ready 0)
    {s : T.X.Fn} (hs : s ∈ L.sects) (e : T.ofSection D L s = a) :
    a ∈ T.level D W ∧ T.levelSection D W a = (T.levelLine D W - L).canon 0 * s := by
  have ht := Line.mul_mem r.rigid.mem hs
  rw [sub_add_cancel] at ht
  exact realize h ht ((T.ofSection_canon h.1 hL (T.levelLine_strict h.2)
    (Line.ready_sub.mp r).2 hs).trans e)

variable [Seeds T]

lemma transition [CubeLaw] (hn : 0 < n) (ha : a ∈ T.level D W) :
    a ∈ T.level (D*n) W ∧
    T.levelSection (D*n) W a =
      T.E.widthPullN kbI color (D ^ 2 • W) n (T.levelSection D W a) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := Seeds.valid ha h0
  have hl := T.levelLine_strict h.2
  have r : (T.levelLine (D*n) W - (T.levelLine D W).pull (n • 𝟙 T.X)).Ready 0 := by
    rw [levelLine, scale]
    exact T.E.ready_width_nsmul kbI h.2 n
  rw [Curve.widthPullN, ← scale, Line.cpull_def]
  exact realize_canon (h.up hn) (hl.pull_nsmul n) r (Line.comap_mem _ _ (T.levelSection_mem ..))
    ((T.ofSection_transition h.1 hn hl (T.levelSection_mem ..)).trans
      (T.ofLevel_levelSection ha))

private lemma mul_lvl (ha : a ∈ T.level D W) (hb : b ∈ T.level D V) :
    a*b ∈ T.level D (W+V) := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain rfl | hb0 := eq_or_ne b 0
  · simp
  obtain ⟨hD,hW⟩ := Seeds.valid ha ha0
  obtain ⟨-,hV⟩ := Seeds.valid hb hb0
  rw [← T.ofLevel_levelSection ha, ← T.ofLevel_levelSection hb,
    ← T.ofLevel_mul hD hW hV (T.levelSection_mem ..) (T.levelSection_mem ..)]
  exact T.ofLevel_mem hD (by rw [smul_add]; exact hW.add hV) _

omit [Seeds T] in

private lemma lvl_zero (hD : 0 < D) : T.level D 0 = 1 := by
  apply le_antisymm
  · intro a ha
    let s := T.levelSection D 0 a
    have h : s ∈ T.X.Reg := by
      rw [← Line.mem_zero, ← T.levelLine_zero D]
      exact T.levelSection_mem ..

    let c : KB := s (0 : T.X (.self KB))
    have e : c • (1 : T.X.Fn) = s := by
      rw [Algebra.smul_def, mul_one]
      refine Fn.ext _ _ ?_
      intro R x
      let g : Grid (fun _ : Unit => LR.self KB) R := .one (Algebra.ofId KB R)
      have hx := reg_const h (T.X.map g (fun _ => 0)) x
      rw [mem_Reg.mp h g] at hx
      exact hx
    have he := congrArg (T.ofLevel D 0) e
    rw [map_smul, T.ofLevel_one hD, Algebra.smul_def, mul_one] at he
    exact (Submodule.mem_one).mpr ⟨c, he.trans (T.ofLevel_levelSection ha)⟩
  · rw [Submodule.one_le, ← T.ofLevel_one hD]
    exact T.ofLevel_mem hD (by rw [smul_zero]; exact .zero) _

lemma levels [CubeLaw] [Curve.WidthRank] : T.Levels where
  level_le D W a ha := by
    obtain rfl | ha0 := eq_or_ne a 0
    · exact Submodule.zero_mem _
    have h := Seeds.valid ha ha0
    rw [← T.ofLevel_levelSection ha]
    exact T.ofSection_mem h.1 (T.levelLine_strictWidth h.2) _
  eventually_level := Seeds.mem.mp
  finite_level D W := by
    by_cases h : Valid D W
    · have : Module.Finite KB (T.levelLine D W).sects := Curve.WidthRank.finite ..
      exact Module.Finite.equiv (T.levelEquiv h.1 h.2).symm
    have hz : T.level D W = ⊥ := eq_bot_iff.mpr fun a ha =>
      (Submodule.mem_bot _).mpr (not_not.mp fun hn => h (Seeds.valid ha hn))
    rw [hz]; infer_instance
  mul_level := mul_lvl
  level_zero := lvl_zero
  level_mono hD' e W a ha := by
    obtain ⟨n,rfl⟩ := e
    exact (transition (Nat.pos_of_mul_pos_left hD') ha).1
  level_standard := Seeds.valid

lemma mul_mem (ha : a ∈ T.H W) (hb : b ∈ T.H V) :
    a*b ∈ T.H (W+V) :=
  Seeds.mem.mpr (((Seeds.mem.mp ha).and (Seeds.mem.mp hb)).mono fun _ h => mul_lvl h.1 h.2)

lemma h_zero : T.H 0 = 1 := by
  ext a
  rw [Seeds.mem]
  exact ((eventually_congr (divFilter.eventually_pos.mono fun D hD =>
    show a ∈ T.level D 0 ↔ a ∈ (1 : Submodule KB T.A) by rw [lvl_zero hD])).trans eventually_const)

lemma allowed (ha : a ∈ T.H W) (h0 : a ≠ 0) : W.Allowed :=
  let ⟨_,hl⟩ := (Seeds.mem.mp ha).exists
  (Seeds.valid hl h0).allowed

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/Pull.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space Filter

variable {T : Tower} [T.CoreBridge] {D D' : ℕ} {W V : HMat ℕ} {I : Finset ℕ} {a : T.A}
  {P B : QMat ℕ ℕ}

lemma on_scale (h : W.On I) (D : ℕ) : (D^2 • W).On I := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact h.smul _

lemma congr_level (hon : W.On I) {Y : Space KB} {f g : Y ⟶ T.X}
    (he : ∀ i ∈ I, f ≫ T.E.axis KB color i = g ≫ T.E.axis KB color i) (D) (a : T.A) :
    f.comap (T.levelSection D W a) = g.comap (T.levelSection D W a) :=
  T.E.width_sect_comap kbI color (on_scale hon D) (T.levelSection_mem ..) he

lemma pull_plain (hW : Valid D W) (hV : Valid D V)
    (hP : P.Integral True color color)
    (hl : (T.levelLine D W).pull (T.E.lin kbI color color P) = T.levelLine D V)
    (ha : a ∈ T.level D W) :
    T.pull P a ∈ T.level D V ∧
    T.levelSection D V (T.pull P a) =
      (T.E.lin kbI color color P).comap (T.levelSection D W a) := by
  have hs := T.levelSection_mem D W a
  apply realize hV
  · rw [← hl]
    exact Line.comap_mem _ _ hs
  · rw [ofLevel, ← hl, ← T.pull_ofSection hW.1 hW.1 (T.levelLine_strict hW.2) hP rfl hs]
    exact congrArg (T.pull P) (T.ofLevel_levelSection ha)

variable [Seeds T]

lemma pull_diag (hon : W.On I) (ha : a ∈ T.H W) :
    T.pull (.diagId I) a = a := by
  obtain rfl | h0 := eq_or_ne a 0
  · rw [map_zero]
  obtain ⟨D,hl⟩ := (Seeds.mem.mp ha).exists
  have h := Seeds.valid hl h0
  have he : (T.levelLine D W).pull (T.E.lin kbI color color (.diagId I)) = T.levelLine D W := by
    rw [levelLine, Curve.pull_width_diagId, (on_scale hon D).pull_diagId]
  obtain ⟨hh,e⟩ := pull_plain h h (.diagId I) he hl
  exact T.levelSection_inj hh hl (e.trans
    (T.E.width_sect_diagId kbI color (on_scale hon D) (T.levelSection_mem ..)))

variable [CubeLaw]

lemma pull_level (hD' : 0 < D') (hW : (D^2 • W).Doubled True color)
    (hB : B.Integral True color color) (e : D' • P = D • B)
    (ha : a ∈ T.level D W) :
    T.pull P a ∈ T.level D' (W.pull P) ∧
    T.levelSection D' (W.pull P) (T.pull P a) =
      T.E.widthPull kbI color color (D^2 • W) B (T.levelSection D W a) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := Seeds.valid ha h0
  have hw : (D^2 • W).pull B = D'^2 • W.pull P := by
    rw [width_nsmul_pull, ← width_pull_nsmul, ← width_pull_nsmul, e]
  have hV : Valid D' (W.pull P) :=
    ⟨hD',by rw [← hw]; exact (hW.pull hB).standard⟩
  have ready := T.E.ready_lin kbI hW hB
  rw [hw] at ready
  rw [Curve.widthPull, hw, Line.cpull_def]
  have hl := T.levelLine_strict h.2
  have hs := T.levelSection_mem D W a
  refine realize_canon hV (hl.pull hB) ready (Line.comap_mem _ _ hs) ?_
  rw [← T.pull_ofSection h.1 hD' hl hB e hs]
  exact congrArg (T.pull P) (T.ofLevel_levelSection ha)

lemma pull_mem [T.Levels] (hP : P.Allowed) (ha : a ∈ T.H W) :
    T.pull P a ∈ T.H (W.pull P) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := allowed ha h0
  obtain ⟨D,hl,hW⟩ := ((Seeds.mem.mp ha).and h.eventually_doubled_sq).exists
  obtain ⟨n,hn,hB⟩ := (divFilter.eventually_pos.and hP.eventually_integral).exists
  exact T.level_le _ _ (pull_level (Nat.mul_pos (Seeds.valid hl h0).1 hn)
    hW hB (mul_smul ..) hl).1

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/Coords.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space

private abbrev w (i n : ℕ) : HMat ℕ := n • HMat.diagId {i}

private lemma valid_w (i n) : Valid 1 (w i n) :=
  ⟨Nat.one_pos, ((HMat.Standard.diagId _).nsmul _).nsmul _⟩

variable (T : Tower) [T.CoreBridge] (i : ℕ)

private lemma line_w (n : ℕ) :
    T.levelLine 1 (w i n) = (n • (T.curve i).theta KB).pull (T.E.axis KB color i) := by
  rw [w, T.levelLine_nsmul (((HMat.Standard.diagId _).nsmul _)), levelLine, one_pow,
    one_smul, Curve.width_diagId_singleton, Line.pull_nsmul]
  rfl

private def val (n : ℕ) : ((T.curve i).X KB).Fn →ₗ[KB] T.A :=
  T.ofLevel 1 (w i n) ∘ₗ (T.E.axis KB color i).comap.toLinearMap

private lemma on_axis {s} {n : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects) :
    (T.E.axis KB color i).comap s ∈ (T.levelLine 1 (w i n)).sects := by
  rw [line_w]
  exact Line.comap_mem _ _ hs

private lemma val_mul {s t} {n m : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects)
    (ht : t ∈ (m • (T.curve i).theta KB).sects) :
    val T i (n + m) (s*t) = val T i n s * val T i m t := by
  change T.ofLevel _ _ ((T.E.axis KB color i).comap (s*t)) = _
  rw [map_mul, w, add_smul]
  exact T.ofLevel_mul Nat.one_pos (valid_w i n).2 (valid_w i m).2
    (on_axis T i hs) (on_axis T i ht)

private lemma val_pow {s} {n : ℕ} (hs : s ∈ (n • (T.curve i).theta KB).sects) (k : ℕ) :
    val T i (k*n) (s^k) = val T i n s ^ k := by
  change T.ofLevel _ _ ((T.E.axis KB color i).comap (s^k)) = _
  rw [map_pow, w, mul_smul]
  exact T.ofLevel_pow Nat.one_pos (valid_w i n).2 (on_axis T i hs) k

omit [T.CoreBridge] in

private lemma z_mem : (T.curve i).sz KB ∈ ((1:ℕ) • (T.curve i).theta KB).sects := by
  rw [one_smul]
  exact (T.curve i).sz_mem KB

variable [Seeds T]

private lemma vx : T.sx i = val T i 2 ((T.curve i).sx KB) := Seeds.sx i

private lemma vy : T.sy i = val T i 3 ((T.curve i).sy KB) := Seeds.sy i

private lemma vz : T.sz i = val T i 1 ((T.curve i).sz KB) := by
  rw [Seeds.sz, val, w, one_smul]
  rfl

lemma equation : T.sy i ^ 2 =
    T.sx i ^ 3 + (T.curve i).a * T.sx i * T.sz i ^ 4 + (T.curve i).b * T.sz i ^ 6 := by
  have hz : (T.curve i).sz KB ^ 4 ∈ ((4*1:ℕ) • (T.curve i).theta KB).sects := by
    rw [mul_smul]
    exact Line.pow_mem (z_mem T i) _
  have hx := (T.curve i).sx_mem KB
  rw [mul_assoc, vx, vy, vz,
    ← val_pow T i ((T.curve i).sy_mem KB), ← val_pow T i hx, ← val_pow T i (z_mem T i),
    ← val_pow T i (z_mem T i), ← val_mul T i hx hz,
    ← zsmul_eq_mul, ← zsmul_eq_mul, ← map_zsmul, ← map_zsmul]
  norm_num only [Nat.reduceMul, Nat.reduceAdd]
  rw [← map_add, ← map_add]
  apply congrArg (val T i 6)
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc]
  refine Fn.ext _ _ fun P => ?_
  exact P.eqn

lemma sx_bpf : T.Bpf (T.sx i) (T.sz i) := by
  rw [vx, vz]
  apply (T.ofLevel_bpf Nat.one_pos (valid_w i 2).2 (valid_w i 1).2
    (on_axis T i ((T.curve i).sx_mem KB)) (on_axis T i (z_mem T i))).mpr
  intro R P
  exact (T.E.axis KB color i P).x_or_z

lemma sy_bpf : T.Bpf (T.sy i) (T.sz i) := by
  rw [vy, vz]
  apply (T.ofLevel_bpf Nat.one_pos (valid_w i 3).2 (valid_w i 1).2
    (on_axis T i ((T.curve i).sy_mem KB)) (on_axis T i (z_mem T i))).mpr
  intro R x
  let P := T.E.axis KB color i x
  change IsUnit P.y ∨ IsUnit P.z
  refine or_iff_not_imp_right.mpr fun h => ?_
  rw [(P.near h).2]
  exact (P.near h).1

lemma sx_one : T.sx i ∈ T.level 1 ((2:ℕ) • HMat.diagId {i}) ∧
    T.levelSection 1 ((2:ℕ) • HMat.diagId {i}) (T.sx i) =
      (T.E.axis KB color i).comap ((T.curve i).sx KB) :=
  realize (valid_w i 2) (on_axis T i ((T.curve i).sx_mem KB)) (Seeds.sx i).symm

lemma sy_one : T.sy i ∈ T.level 1 ((3:ℕ) • HMat.diagId {i}) ∧
    T.levelSection 1 ((3:ℕ) • HMat.diagId {i}) (T.sy i) =
      (T.E.axis KB color i).comap ((T.curve i).sy KB) :=
  realize (valid_w i 3) (on_axis T i ((T.curve i).sy_mem KB)) (Seeds.sy i).symm

lemma sz_one : T.sz i ∈ T.level 1 (HMat.diagId {i}) ∧
    T.levelSection 1 (HMat.diagId {i}) (T.sz i) =
      (T.E.axis KB color i).comap ((T.curve i).sz KB) := by
  have h := realize (T := T) (valid_w i 1) (on_axis T i (z_mem T i)) (vz T i).symm
  simpa only [w, one_smul] using h

variable {T i} {j : ℕ} {P : QMat ℕ ℕ} [T.Levels]

private lemma pull_val (s : ∀ c : Color, ((c.curve T.E).X KB).Fn)
    (n : ℕ) (hs : s (color i) ∈ (n • (T.curve i).theta KB).sects)
    (hP : P.Allowed) (he : QMat.unitRow i * P = QMat.unitRow j) :
    T.pull P (val T i n (s (color i))) = val T j n (s (color j)) := by
  have hp (k) : P i k = if k = j then 1 else 0 := by
    rw [← QMat.unitRow_mul_apply _ _ (), he, QMat.unitRow_apply]
  have hc : color i = color j := hP.color (by rw [hp, ite_eq_left rfl]; exact one_ne_zero)
  let B := QMat.diagId {i} * P
  have hBi (k) : B i k = if k = j then 1 else 0 := by
    unfold B
    rw [QMat.diagId_mul_apply, ite_eq_left (Finset.mem_singleton_self _), hp]
  have hB : B.Integral True color color := by
    have hBa : B.Allowed := (QMat.Graded.diagId _).mul hP
    refine ⟨hBa.color, ?_⟩
    intro k l
    dsimp only [B]
    simp only [QMat.diagId_mul_apply, Finset.mem_singleton]
    split
    · subst k
      rw [hp]
      split
      · exact OneMemClass.one_mem _
      · exact zero_mem _
    · exact zero_mem _
  have he' := T.E.lin_axis_proj kbI color color (j := j)
    ((hBi j).trans (ite_eq_left rfl)) (fun k h => (hBi k).trans (ite_eq_right h))
  have hlevel : val T i n (s (color i)) ∈ T.level 1 (w i n) :=
    T.ofLevel_mem Nat.one_pos (valid_w i n).2 _
  have hon : (w i n).On {i} := by
    rw [w, ← Nat.cast_smul_eq_nsmul ℝ]
    exact (HMat.on_diagId _).smul _
  rw [← pull_diag hon (T.level_le _ _ hlevel), Seeds.pull_pull hP (.diagId _)]
  unfold val
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [ofLevel, ofLevel, T.pull_ofSection Nat.one_pos Nat.one_pos
    (T.levelLine_strict (valid_w i n).2) hB rfl (on_axis T i hs), line_w, line_w,
    ← Line.pull_comp, ← comp_comap, he']
  unfold Tower.curve
  rw [hc, Curve.axisAt_self]

lemma pull_coords (hP : P.Allowed) (he : QMat.unitRow i * P = QMat.unitRow j) :
    T.pull P (T.sx i) = T.sx j ∧ T.pull P (T.sy i) = T.sy j ∧ T.pull P (T.sz i) = T.sz j := by
  simp only [vx,vy,vz]
  exact ⟨pull_val (fun c => (c.curve T.E).sx KB) _ ((T.curve i).sx_mem KB) hP he,
    pull_val (fun c => (c.curve T.E).sy KB) _ ((T.curve i).sy_mem KB) hP he,
    pull_val (fun c => (c.curve T.E).sz KB) _ (z_mem T i) hP he⟩

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end
