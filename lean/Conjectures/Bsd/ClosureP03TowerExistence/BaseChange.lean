import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Comparison

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/H/Exact.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

lemma exact_transfer {M N P M' N' P' : Type*} [Zero P] [Zero P']
    {f : M → N} {g : N → P} {f' : M' → N'} {g' : N' → P'} (h : Exact f' g')
    {a : M → M'} {b : N → N'} {c : P → P'}
    (ha : Surjective a) (hb : Injective b) (hc : Injective c)
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ y, g' (b y) = c (g y))
    (hz : c 0 = 0) : Exact f g := by
  intro y
  rw [←hc.eq_iff,←hg,hz,h]
  constructor
  · rintro ⟨x',hx⟩
    obtain ⟨x,rfl⟩ := ha x'
    rw [hf] at hx
    exact ⟨x,hb hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨a x,hf x⟩

namespace Bundle

variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}

variable {ha : a ∈ V.hom P}

section Family

variable {W : ι → Space A} {u : ∀ i, W i ⟶ X}

variable {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}

variable {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}

lemma ChartSESFamily.les [X.Admissible] (e : ChartSESFamily ha u hb) :
    LES (Hmap ha) (HpreFamily u hb) (boundaryFamily ha u hb) :=
  e.les_core

lemma ChartSESFamily.les_pull [X.Admissible]
    (e : ChartSESFamily ha u (fun i => (P.pull (u i)).one_mem)) :
    LES (Hmap ha) (fun n => LinearMap.pi fun i => P.Hpull (u i) n)
      (boundaryPullFamily ha u) := by
  have eq : HpreFamily u (fun i => (P.pull (u i)).one_mem) =
      (fun n => LinearMap.pi fun i => P.Hpull (u i) n) :=
    funext fun _ => LinearMap.ext fun _ => funext fun _ => Hmap_one _
  rw [←eq]
  exact e.les

end Family

section Single

variable {Q : Bundle Y q} {b : Matrix q p Y.Fn} {u : Y ⟶ X}

variable {hb : b ∈ (P.pull u).hom Q}

lemma ChartSES.family (e : ChartSES ha u hb) :
    ChartSESFamily ha (W := fun _ : Unit => Y) (Q := fun _ => Q) (b := fun _ => b)
      (fun _ => u) (fun _ => hb) where
  affine _ := e.affine
  injective := e.injective
  exact {U} h z := by
    rw [←e.exact h z]
    exact ⟨fun k => congrFun k (),fun k => funext fun _ => k⟩
  surjective {U} h z := by
    obtain ⟨d,k⟩ := e.surjective h (z ())
    exact ⟨d,funext fun _ => k⟩

lemma ChartSES.of_family
    (e : ChartSESFamily ha (W := fun _ : Unit => Y) (Q := fun _ => Q) (b := fun _ => b)
      (fun _ => u) (fun _ => hb)) :
    ChartSES ha u hb where
  affine := e.affine ()
  injective := e.injective
  exact {U} h z := by
    rw [←e.exact h z]
    exact ⟨fun k => funext fun _ => k,fun k => congrFun k ()⟩
  surjective {U} h z := by
    obtain ⟨d,k⟩ := e.surjective h (fun _ => z)
    exact ⟨d,congrFun k ()⟩

lemma ChartSES.les [X.Admissible] (e : ChartSES ha u hb) :
    LES (Hmap ha) (fun n => (Hmap hb n).comp (P.Hpull u n)) (boundary ha u hb) :=
  e.family.les.transport (fun _ => LinearMap.id) (fun _ => LinearMap.id)
    (fun _ => LinearMap.proj ())
    (fun _ => bijective_id) (fun _ => bijective_id)
    (fun _ => ⟨fun _ _ eq => funext fun _ => eq,fun x => ⟨fun _ => x,rfl⟩⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma ChartSES.les_pull [X.Admissible] (e : ChartSES ha u (P.pull u).one_mem) :
    LES (Hmap ha) (P.Hpull u) (boundaryPull ha u) := by
  have eq : (fun n => (Hmap (P.pull u).one_mem n).comp (P.Hpull u n)) = P.Hpull u :=
    funext fun _ => LinearMap.ext fun _ => Hmap_one _
  rw [←eq]
  exact e.les

end Single

section Short

variable {Q : Bundle X q} {b : Matrix q p X.Fn}

lemma ChartSES.of_split (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (h : Mat.Split a b) :
    ChartSES ha (𝟙 X) hb where
  affine := .id X
  injective {U} _ := Γmap_injective (comap_mem U.ι ha) (h.mono.map _)
  exact {U} _ := (Γmap_exact (comap_mem U.ι ha) (comap_mem U.ι hb) (h.map _) : _)
  surjective {U} k := (Γmap_surjective k.affine (comap_mem U.ι hb) (h.epi.map _) : _)

lemma les [X.Admissible] (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (h : Mat.Split a b) :
    LES (Hmap ha) (Hmap hb) (delta ha hb) := by
  have eq : (fun n => (Hmap hb n).comp (P.Hpull (𝟙 X) n)) = Hmap hb := by
    funext n
    exact LinearMap.ext fun x => congrArg (Hmap hb n) (P.Hpull_id x)
  rw [←eq]
  exact (ChartSES.of_split ha hb h).les

end Short

lemma ChartSES.of_divisor {P : Bundle X m} {u : Y ⟶ X} {L : Line X} {s : X.Fn}
    (ha : s • 1 ∈ V.hom P) (h : Divisor s u)
    (hs : s ∈ L.sects) (e : V.twist L = P) :
    ChartSES ha u (P.pull u).one_mem :=
  .of_family (.of_divisor ha h.family hs e)

end Bundle

namespace Line

variable {L M : Line X} {s : X.Fn}

lemma chartSES (hs : s ∈ (M-L).sects) {u : Y ⟶ X} (h : Divisor s u) :
    Bundle.ChartSES (bundle_hom hs) u (M.bundle.pull u).one_mem :=
  .of_family (chartSESFamily hs h.family)

lemma les [X.Admissible] (hs : s ∈ (M-L).sects) {u : Y ⟶ X} (h : Divisor s u) :
    LES (Hmap hs) (M.Hpull u) (boundary hs u) :=
  (chartSES hs h).les_pull

lemma lesFamily [X.Admissible] (hs : s ∈ (M-L).sects)
    {W : ι → Space A} {u : ∀ i, W i ⟶ X} (h : DivisorFamily s u) :
    LES (Hmap hs) (fun n => LinearMap.pi fun i => M.Hpull (u i) n) (boundaryFamily hs u) :=
  (chartSESFamily hs h).les_pull

lemma Γmap_injective_of_cartier (hs : s ∈ (M-L).sects) (h : X.Cartier s) :
    Injective (Γmap hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have k : s * z.val = 0 := congrArg Subtype.val hz
  apply L.sectsEquiv.injective
  rw [L.sectsEquiv.map_zero]
  apply Subtype.ext
  exact Bundle.eq_zero_of_cartier h (L.sectsEquiv z).property (Matrix.ext fun _ _ => k)

variable [X.Admissible]

lemma exact_divisor (hs : s ∈ (M-L).sects) {u : Y ⟶ X} (h : Divisor s u) :
    Exact (Γmap hs) (M.Γpull u) :=
  have := (h.chartAffine hs).admissible
  exact_transfer ((les hs h).exact_b 0)
    L.toH0_bijective.2 M.toH0_bijective.1 (M.pull u).toH0_bijective.1
    (Hmap_toH0 hs) (M.Hpull_toH0 u) (map_zero _)

lemma Γpull_surjective_of_divisor (hs : s ∈ (M-L).sects) {u : Y ⟶ X}
    (h : Divisor s u) (k : Subsingleton (L.H 1)) : Surjective (M.Γpull u) := by
  have := (h.chartAffine hs).admissible
  intro t
  obtain ⟨z,hz⟩ := ((les hs h).exact_c 0 ((M.pull u).toH0 t)).mp (k.elim _ _)
  obtain ⟨r,rfl⟩ := M.toH0_bijective.2 z
  exact ⟨r,(M.pull u).toH0_bijective.1 ((M.Hpull_toH0 u r).symm.trans hz)⟩

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Serre.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Bundle

def SumRetract (V : Bundle X m) (W : Bundle X p) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → Matrix p m X.Fn) (g : ι → Matrix m p X.Fn),
    (∀ i, f i ∈ V.hom W) ∧ (∀ i, g i ∈ W.hom V) ∧ ∑ i, g i * f i = 1

variable {V : Bundle X m} {W : Bundle X p}

lemma Hmap_resolve [Fintype ι] {f : ι → Matrix p m X.Fn} {g : ι → Matrix m p X.Fn}
    (hf : ∀ i, f i ∈ V.hom W) (hg : ∀ i, g i ∈ W.hom V)
    (e : ∑ i, g i * f i = 1) {n : ℕ} (x : V.H n) :
    ∑ i, Hmap (hg i) n (Hmap (hf i) n x) = x := by
  simp only [← Hmap_mul]
  rw [Hmap_sum _ V.one_mem e, Hmap_one]

lemma SumRetract.subsingleton (h : SumRetract V W) {n : ℕ} (hw : Subsingleton (W.H n)) :
    Subsingleton (V.H n) := by
  obtain ⟨ι,_,_,_,hf,hg,e⟩ := h
  constructor
  intro x y
  rw [← Hmap_resolve hf hg e x, ← Hmap_resolve hf hg e y]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (Subsingleton.elim ..)

lemma SumRetract.concentrated (h : SumRetract V W) {n : ℕ} (hw : W.Concentrated n) :
    V.Concentrated n :=
  fun _ hn => h.subsingleton (hw _ hn)

lemma SumRetract.good [X.Admissible] (h : SumRetract V W) (hw : W.GoodBaseChange) :
    V.GoodBaseChange := by
  obtain ⟨ι,_,f,g,hf,hg,e⟩ := h
  refine goodBaseChange_iff.mpr fun n => (Web.good_pi (fun _ : ι => hw.good n)).retract
    (Web.toPi fun i => HwebMap (hf i) n) (Web.fromPi fun i => HwebMap (hg i) n) ?_
  intro B _ φ x
  exact Hmap_resolve (fun i => extend_mem φ (hf i)) (fun i => extend_mem φ (hg i))
    (by
      simp only [← Matrix.map_mul]
      have := congrArg (fun z : Matrix m m X.Fn => z.map (X.extend φ)) e
      rw [Mat.map_one] at this
      rw [← this]
      ext a b : 1
      simp only [Matrix.sum_apply,Matrix.map_apply,map_sum]) x

lemma SumRetract.twist (h : SumRetract V W) (L : Line X) :
    SumRetract (V.twist L) (W.twist L) := by
  simpa only [SumRetract, hom_twist_twist] using h

lemma sumRetract_free : SumRetract (free X m) (free X Unit) := by
  let f (i : m) : Matrix Unit m X.Fn := Matrix.of fun _ j => if j = i then 1 else 0
  refine ⟨m, inferInstance, f, fun i => (f i).transpose,
    fun i => mem_free_free.mpr fun _ j => ?_,
    fun i => mem_free_free.mpr fun j _ => ?_, ?_⟩
  · by_cases e : j = i <;> simp [f,e]
  · by_cases e : j = i <;> simp [f,e]
  ext i j : 1
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, f]

lemma sumRetract_copies (L : Line X) : SumRetract ((free X m).twist L) L.bundle := by
  rw [← Line.free_twist]
  exact sumRetract_free.twist L

end Bundle

open Bundle

namespace Line

variable {L : Line X}

lemma Concentrated.copies {i : ℕ} (h : L.Concentrated i) :
    ((free X m).twist L).Concentrated i :=
  (sumRetract_copies L).concentrated h

lemma Acyclic.copies (h : L.Acyclic) : ((free X m).twist L).Acyclic :=
  Concentrated.copies h

lemma GoodBaseChange.copies [X.Admissible] (h : L.GoodBaseChange) :
    ((free X m).twist L).GoodBaseChange :=
  (sumRetract_copies L).good h

end Line

namespace Ex

variable {M N P : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
  {f : M →ₗ[A] N} {g : N →ₗ[A] P}

lemma inj (h : Exact f g) (hm : Subsingleton M) : Injective g := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (h _).mp hy
  rw [Subsingleton.elim x 0, map_zero]

lemma surj (h : Exact f g) (hp : Subsingleton P) : Surjective f :=
  fun _ => (h _).mp (Subsingleton.elim ..)

lemma subsing (h : Exact f g) (hm : Subsingleton M) (hp : Subsingleton P) :
    Subsingleton N :=
  (surj h hp).subsingleton

lemma subsing_bij (hf : Bijective f) : Subsingleton M ↔ Subsingleton N :=
  ⟨fun _ => hf.2.subsingleton, fun _ => hf.1.subsingleton⟩

end Ex

namespace Bundle

structure Step (V : Bundle X m) (P : Bundle X p) (Q : Bundle X q) where
  i : Matrix p m X.Fn
  hi : i ∈ V.hom P
  j : Matrix q p X.Fn
  hj : j ∈ P.hom Q
  split : Mat.Split i j
  acyclic : P.Acyclic
  good : P.GoodBaseChange

lemma exists_step [hp : X.Projective] (V : Bundle X m) :
    ∃ k d : ℕ, ∃ P : Bundle X (Fin k), ∃ Q : Bundle X (Fin d), Nonempty (Step V P Q) := by
  obtain ⟨L,h⟩ := hp.exists_polar
  obtain ⟨N,hN⟩ := h.positive
  obtain ⟨n,hn,k,i,hi,e⟩ := ((Filter.eventually_ge_atTop N).and (h.ample.eventually_mono V)).exists
  obtain ⟨d,Q,j,hj,s⟩ := exists_coker hi e
  exact ⟨k,d,_,Q,⟨i,hi,j,hj,s,(hN n hn).1.copies,(hN n hn).2.copies⟩⟩

namespace Step

variable [X.Admissible] {V : Bundle X m} {P : Bundle X p} {Q : Bundle X q}

variable (s : Step V P Q)

def base (φ : A →+* B) : Step (V.base φ) (P.base φ) (Q.base φ) where
  i := s.i.map (X.extend φ)
  hi := extend_mem φ s.hi
  j := s.j.map (X.extend φ)
  hj := extend_mem φ s.hj
  split := s.split.map _
  acyclic := s.acyclic.base s.good φ
  good := s.good.base φ

lemma les : LES (Hmap s.hi) (Hmap s.hj) (delta s.hi s.hj) :=
  Bundle.les s.hi s.hj s.split

lemma surj (n : ℕ) : Surjective (delta s.hi s.hj n) :=
  Ex.surj (s.les.exact_a n) (s.acyclic _ (Nat.succ_ne_zero _))

lemma bij (n : ℕ) : Bijective (delta s.hi s.hj (n+1)) :=
  ⟨Ex.inj (s.les.exact_c _) (s.acyclic _ (Nat.succ_ne_zero _)), s.surj _⟩

end Step

lemma finite_H_field {F : Type} [Field F] {T : Space F} [T.Projective]
    (V : Bundle T m) (n : ℕ) : Module.Finite F (V.H n) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,_,⟨s⟩⟩ := V.exists_step
    have := s.good.finite 0
    exact Module.Finite.of_injective _ s.les.inj_zero
  | succ n ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    have := ih Q
    exact Module.Finite.of_surjective _ (s.surj n)

end Bundle

namespace Line.Polar

open Filter

variable {L : Line X}

private lemma step_acyclic (h : L.Polar) {T : ι → X.Subspace} (a : Atlas T)
    (d : ℕ) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≠ 0, Nat.card ι ≤ i + d →
      Subsingleton ((V.twist (n • L)).H i) := by
  have := a.admissible
  induction d generalizing m with
  | zero =>
    exact Eventually.of_forall fun _ _ _ hi => Bundle.H_subsingleton _ a hi
  | succ d ih =>
    obtain ⟨r,k,g,hg,e⟩ := (h.ample.eventually_epi V).exists
    obtain ⟨l,U,f,hf,s⟩ := exists_ker hg e
    obtain ⟨N,hN⟩ := h.positive
    refine ((ih U).and (eventually_ge_atTop (r+N))).mono fun n ⟨hu,hn⟩ i hi hd => ?_
    have van : (((free X (Fin k)).twist (-(r • L))).twist (n • L)).Acyclic := by
      have eq : -(r • L) + n • L = (n-r) • L := by
        rw [neg_add_eq_sub, sub_eq_iff_eq_add, ← add_smul, Nat.sub_add_cancel (by omega : r ≤ n)]
      rw [twist_twist, eq]
      exact (hN _ (by omega)).1.copies
    exact Ex.subsing
      ((Bundle.les (twist_mem (n • L) hf) (twist_mem (n • L) hg) s).exact_c i)
      (van i hi) (hu _ (Nat.succ_ne_zero _) (by omega))

lemma eventually_acyclic (h : L.Polar) (V : Bundle X m) :
    ∀ᶠ n : ℕ in atTop, (V.twist (n • L)).Acyclic := by
  obtain ⟨ι,_,a,_⟩ := h.ample
  exact (step_acyclic h a (Nat.card ι) V).mono fun _ hn i hi =>
    hn i hi (Nat.le_add_left _ _)

end Line.Polar

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Naturality.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Bundle

variable {m' p' q' : Type} [Fintype m'] [DecidableEq m'] [Fintype p'] [DecidableEq p']
  [Fintype q'] [DecidableEq q']

variable {V : Bundle X m} {P : Bundle X p} {V' : Bundle Y m'} {P' : Bundle Y p'}

variable {a : Matrix p m X.Fn} {a' : Matrix p' m' Y.Fn}

variable {ha : a ∈ V.hom P} {ha' : a' ∈ V'.hom P'}

variable {c : Matrix m' m Y.Fn} {d : Matrix p' p Y.Fn}

variable {n : ℕ}

section Family

variable {W : ι → Space A} {W' : κ → Space A}

variable {Q : ∀ i, Bundle (W i) q} {Q' : ∀ j, Bundle (W' j) q'}

variable {u : ∀ i, W i ⟶ X} {u' : ∀ j, W' j ⟶ Y}

variable {b : ∀ i, Matrix q p (W i).Fn} {b' : ∀ j, Matrix q' p' (W' j).Fn}

variable {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}

variable {hb' : ∀ j, b' j ∈ (P'.pull (u' j)).hom (Q' j)}

lemma ChartSESFamily.natural [X.Admissible] [Y.Admissible]
    (e : ChartSESFamily ha u hb) (e' : ChartSESFamily ha' u' hb')
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    {x : ∀ i, (Q i).H n} {x' : ∀ j, (Q' j).H n}
    (left : a' * c = d * a.map v.comap)
    (right : ∀ j, (b' j * d.map (u' j).comap = 0 ∧ x' j = 0) ∨
      ∃ (i : ι) (r : W' j ⟶ W i) (s : Matrix q' q (W' j).Fn)
          (hs : s ∈ ((Q i).pull r).hom (Q' j)),
        r ≫ u i = u' j ≫ v ∧
        b' j * d.map (u' j).comap = s * (b i).map r.comap ∧
        Hmap hs n ((Q i).Hpull r n (x i)) = x' j) :
    boundaryFamily ha' u' hb' n x' =
      Hmap hc _ (V.Hpull v _ (boundaryFamily ha u hb n x)) :=
  have := e.admissible
  have := e'.admissible
  e'.family_iff.mp ((e.family_iff.mpr rfl).map ha' hb' v hc hd left right)

lemma ChartSESFamily.natural_base [X.Admissible]
    (e : ChartSESFamily ha u hb) (φ : A →+* B)
    {a₂ : Matrix p m (X.base φ).Fn} {ha₂ : a₂ ∈ (V.base φ).hom (P.base φ)}
    {b₂ : ∀ i, Matrix q p ((W i).base φ).Fn}
    {hb₂ : ∀ i, b₂ i ∈ ((P.base φ).pull ((u i).base φ)).hom ((Q i).base φ)}
    (e₂ : ChartSESFamily ha₂ (fun i => (u i).base φ) hb₂)
    (left : a₂ = a.map (X.extend φ)) (right : ∀ i, b₂ i = (b i).map ((W i).extend φ))
    (x : ∀ i, (Q i).H n) :
    boundaryFamily ha₂ (fun i => (u i).base φ) hb₂ n
        (fun i => (Q i).Hbase φ n (x i)) =
      V.Hbase φ _ (boundaryFamily ha u hb n x) := by
  have := e.admissible
  have k := funext right
  subst a₂ b₂
  exact e₂.family_iff.mp ((e.family_iff.mpr rfl).base φ)

end Family

section Single

variable {Z' : Space A} {u : Z ⟶ X} {u' : Z' ⟶ Y}

variable {Q : Bundle Z q} {Q' : Bundle Z' q'}

variable {b : Matrix q p Z.Fn} {b' : Matrix q' p' Z'.Fn} {s : Matrix q' q Z'.Fn}

variable {hb : b ∈ (P.pull u).hom Q} {hb' : b' ∈ (P'.pull u').hom Q'}

lemma ChartSES.natural [X.Admissible] [Y.Admissible]
    (e : ChartSES ha u hb) (e' : ChartSES ha' u' hb')
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    (r : Z' ⟶ Z) (hs : s ∈ (Q.pull r).hom Q')
    (eq : r ≫ u = u' ≫ v)
    (left : a' * c = d * a.map v.comap)
    (right : b' * d.map u'.comap = s * b.map r.comap)
    (x : Q.H n) :
    boundary ha' u' hb' n (Hmap hs n (Q.Hpull r n x)) =
      Hmap hc _ (V.Hpull v _ (boundary ha u hb n x)) :=
  e.family.natural e'.family v hc hd left (fun _ => .inr ⟨(),r,s,hs,eq,right,rfl⟩)
    (x := fun _ => x) (x' := fun _ => Hmap hs n (Q.Hpull r n x))

lemma ChartSES.natural_base [X.Admissible] (e : ChartSES ha u hb) (φ : A →+* B)
    {a₂ : Matrix p m (X.base φ).Fn} {ha₂ : a₂ ∈ (V.base φ).hom (P.base φ)}
    {b₂ : Matrix q p (Z.base φ).Fn}
    {hb₂ : b₂ ∈ ((P.base φ).pull (u.base φ)).hom (Q.base φ)}
    (e₂ : ChartSES ha₂ (u.base φ) hb₂)
    (left : a₂ = a.map (X.extend φ)) (right : b₂ = b.map (Z.extend φ)) (x : Q.H n) :
    boundary ha₂ (u.base φ) hb₂ n (Q.Hbase φ n x) =
      V.Hbase φ _ (boundary ha u hb n x) :=
  e.family.natural_base φ e₂.family left (fun _ => right) (fun _ => x)

end Single

section Delta

variable {Q : Bundle X q} {Q' : Bundle Y q'}

variable {b : Matrix q p X.Fn} {b' : Matrix q' p' Y.Fn} {s : Matrix q' q Y.Fn}

variable [X.Admissible]

lemma delta_natural [Y.Admissible]
    (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (e : Mat.Split a b)
    (ha' : a' ∈ V'.hom P') (hb' : b' ∈ P'.hom Q') (e' : Mat.Split a' b')
    (v : Y ⟶ X) (hc : c ∈ (V.pull v).hom V') (hd : d ∈ (P.pull v).hom P')
    (hs : s ∈ (Q.pull v).hom Q')
    (left : a' * c = d * a.map v.comap)
    (right : b' * d = s * b.map v.comap)
    (x : Q.H n) :
    delta ha' hb' n (Hmap hs n (Q.Hpull v n x)) =
      Hmap hc _ (V.Hpull v _ (delta ha hb n x)) :=
  (ChartSES.of_split ha hb e).natural (.of_split ha' hb' e') v hc hd v hs rfl left right x

lemma Hpull_delta [Y.Admissible]
    (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (e : Mat.Split a b)
    (v : Y ⟶ X) (x : Q.H n) :
    V.Hpull v _ (delta ha hb n x) =
      delta (comap_mem v ha) (comap_mem v hb) n (Q.Hpull v n x) := by
  have k := delta_natural ha hb e (comap_mem v ha) (comap_mem v hb) (e.map _) v
    (one_mem _) (one_mem _) (one_mem _)
    (by rw [Matrix.mul_one,Matrix.one_mul]) (by rw [Matrix.mul_one,Matrix.one_mul]) x
  rw [Hmap_one,Hmap_one] at k
  exact k.symm

lemma Hbase_delta (ha : a ∈ V.hom P) (hb : b ∈ P.hom Q) (e : Mat.Split a b)
    (φ : A →+* B) (x : Q.H n) :
    V.Hbase φ _ (delta ha hb n x) =
      delta (extend_mem φ ha) (extend_mem φ hb) n (Q.Hbase φ n x) :=
  ((ChartSES.of_split ha hb e).natural_base φ
    (.of_split (extend_mem φ ha) (extend_mem φ hb) (e.map _)) rfl rfl x).symm

end Delta

end Bundle

namespace Line

variable {L M : Line X} {L' M' : Line Y}

variable {s : X.Fn} {s' a b : Y.Fn}

variable {n : ℕ}

lemma comap_mem_sq {Z' : Space A} {u : Z ⟶ X} {u' : Z' ⟶ Y} {v : Y ⟶ X} {r : Z' ⟶ Z}
    (hb : b ∈ (M' - M.pull v).sects) (sq : r ≫ u = u' ≫ v) :
    u'.comap b ∈ (M'.pull u' - (M.pull u).pull r).sects := by
  change _ ∈ (M'.pull u' - M.pull (r ≫ u)).sects
  rw [sq]
  exact (comap_mem_sub u' hb : _)

variable [X.Admissible]

section Family

variable {W : ι → Space A} {W' : κ → Space A}

variable {u : ∀ i, W i ⟶ X} {u' : ∀ j, W' j ⟶ Y}

lemma boundaryFamily_natural [Y.Admissible]
    (hs : s ∈ (M-L).sects) (h : DivisorFamily s u)
    (hs' : s' ∈ (M'-L').sects) (h' : DivisorFamily s' u')
    (v : Y ⟶ X) (ha : a ∈ (L' - L.pull v).sects) (hb : b ∈ (M' - M.pull v).sects)
    (left : s' * a = b * v.comap s)
    {x : ∀ i, (M.pull (u i)).H n} {x' : ∀ j, (M'.pull (u' j)).H n}
    (right : ∀ j, ((u' j).comap b = 0 ∧ x' j = 0) ∨
      ∃ (i : ι) (r : W' j ⟶ W i) (sq : r ≫ u i = u' j ≫ v),
        Hmap (comap_mem_sq hb sq) n ((M.pull (u i)).Hpull r n (x i)) = x' j) :
    boundaryFamily hs' u' n x' =
      Hmap ha _ (L.Hpull v _ (boundaryFamily hs u n x)) := by
  refine (chartSESFamily hs h).natural (chartSESFamily hs' h') v
    (bundle_hom ha : _) (bundle_hom hb : _) ?_ ?_ (x := x) (x' := x')
  · exact Matrix.ext fun _ _ => by simpa [Matrix.mul_apply] using left
  · intro j
    rw [Matrix.one_mul]
    rcases right j with ⟨hz,hx⟩ | ⟨i,r,sq,hx⟩
    · exact .inl ⟨Matrix.ext fun _ _ => hz, hx⟩
    · exact .inr ⟨i,r,_,(bundle_hom (comap_mem_sq hb sq) : _),sq,
        by rw [Mat.map_one,Matrix.mul_one]; rfl, hx⟩

lemma Hbase_boundaryFamily
    (hs : s ∈ (M-L).sects) (h : DivisorFamily s u) (φ : A →+* B)
    (h₂ : DivisorFamily (X.extend φ s) (fun i => (u i).base φ))
    (x : ∀ i, (M.pull (u i)).H n) :
    L.Hbase φ _ (boundaryFamily hs u n x) =
      boundaryFamily (extend_mem_sub φ hs) (fun i => (u i).base φ) n
        (fun i => (M.pull (u i)).Hbase φ n (x i)) :=
  ((chartSESFamily hs h).natural_base φ
    (chartSESFamily (extend_mem_sub φ hs) h₂) rfl (fun _ => (Mat.map_one _).symm) x).symm

end Family

lemma boundary_natural {Z' : Space A} [Y.Admissible]
    (hs : s ∈ (M-L).sects) {u : Z ⟶ X} (h : Divisor s u)
    (hs' : s' ∈ (M'-L').sects) {u' : Z' ⟶ Y} (h' : Divisor s' u')
    (v : Y ⟶ X) (ha : a ∈ (L' - L.pull v).sects) (hb : b ∈ (M' - M.pull v).sects)
    (left : s' * a = b * v.comap s)
    (r : Z' ⟶ Z) (sq : r ≫ u = u' ≫ v)
    (x : (M.pull u).H n) :
    boundary hs' u' n (Hmap (comap_mem_sq hb sq) n ((M.pull u).Hpull r n x)) =
      Hmap ha _ (L.Hpull v _ (boundary hs u n x)) :=
  boundaryFamily_natural hs h.family hs' h'.family v ha hb left
    (x := fun _ => x) (x' := fun _ => Hmap (comap_mem_sq hb sq) n ((M.pull u).Hpull r n x))
    (fun _ => .inr ⟨(),r,sq,rfl⟩)

lemma Hbase_boundary (hs : s ∈ (M-L).sects) {u : Z ⟶ X} (h : Divisor s u)
    (φ : A →+* B) (h₂ : Divisor (X.extend φ s) (u.base φ)) (x : (M.pull u).H n) :
    L.Hbase φ _ (boundary hs u n x) =
      boundary (extend_mem_sub φ hs) (u.base φ) n ((M.pull u).Hbase φ n x) :=
  Hbase_boundaryFamily hs h.family φ h₂.family (fun _ => x)

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Fiber.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Function

variable {A B : Type} [CommRing A] [CommRing B]

namespace Web

def ZeroFields (U : Web A) : Prop :=
  ∀ {F : Type} [Field F] (φ : A →+* F), Subsingleton (U.fiber φ)

lemma ZeroAll.fields {U : Web A} (h : U.ZeroAll) : U.ZeroFields := fun φ => h φ

structure Row (V P Q D : Web A) where
  i : Hom V P
  p : Hom P Q
  δ : Hom Q D
  inj : ∀ {B} [CommRing B] (φ : A →+* B), Injective (i.app φ)
  exact₁ : ExactAll i p
  exact₂ : ExactAll p δ
  surj : ∀ {B} [CommRing B] (φ : A →+* B), Surjective (δ.app φ)
  good : P.Good

namespace Row

variable {V P Q D P' Q' D' P'' Q'' D'' : Web A}

variable (s : Row V P Q D) (t : Row Q P' Q' D') (u : Row Q' P'' Q'' D'')

def next : Hom P P' := t.i.comp s.p

lemma exact_next : ExactAll s.i (next s t) := by
  intro B _ φ x
  rw [← s.exact₁ φ x, ← (t.inj φ).eq_iff, map_zero]
  rfl

include s t in

lemma left (h : V.ZeroFields) : V.ZeroAll := by
  obtain ⟨inj,-⟩ := injective_of_fibers s.good t.good (next s t)
    (fun φ => Ex.inj (exact_next s t φ) (h φ))
  intro B _ φ
  have z (x) : (next s t).app φ (s.i.app φ x) = 0 := (exact_next s t φ _).mpr ⟨x,rfl⟩
  exact ⟨fun x y => s.inj φ (inj φ ((z x).trans (z y).symm))⟩

lemma next_next_zero (φ : A →+* B) (x) :
    (next t u).app φ ((next s t).app φ x) = 0 :=
  (exact_next t u φ _).mpr ⟨_,rfl⟩

lemma exact_iff (φ : A →+* B) :
    Exact ((next s t).app φ) ((next t u).app φ) ↔ Subsingleton (D.fiber φ) := by
  constructor
  · intro ex
    have z (d : D.fiber φ) : d = 0 := by
      obtain ⟨y,rfl⟩ := s.surj φ d
      obtain ⟨x,hx⟩ := (ex (t.i.app φ y)).mp ((exact_next t u φ _).mpr ⟨y,rfl⟩)
      exact (s.exact₂ φ _).mpr ⟨x,t.inj φ hx⟩
    exact ⟨fun x y => (z x).trans (z y).symm⟩
  · intro h y
    refine ⟨fun e => ?_, by rintro ⟨x,rfl⟩; exact next_next_zero ..⟩
    obtain ⟨q,rfl⟩ := (exact_next t u φ _).mp e
    obtain ⟨x,rfl⟩ := Ex.surj (s.exact₂ φ) h q
    exact ⟨x,rfl⟩

include s t u in

lemma right (h : D.ZeroFields) : D.ZeroAll ∧ V.Good := by
  obtain ⟨ex,r,-⟩ := contract s.good t.good u.good _ _ (next_next_zero s t u)
    (fun φ => (exact_iff s t u φ).mpr (h φ))
  exact ⟨fun φ => (exact_iff s t u φ).mp (ex φ), r.good_ker s.good _ s.inj (exact_next s t)⟩

include s in

lemma good_q (v : V.Good) (d : D.ZeroAll) : Q.Good :=
  (injective_of_fibers v s.good s.i (fun φ => s.inj φ)).2.good_coker s.good _
    (fun φ => Ex.surj (s.exact₂ φ) (d φ)) s.exact₁

include s in

lemma good_d (v : V.Good) (q : Q.Good) : D.Good :=
  (contract v s.good q s.i s.p
    (fun φ x => (s.exact₁ φ _).mpr ⟨x,rfl⟩) (fun φ => s.exact₁ φ)).2.2.good_coker q _ s.surj s.exact₂

end Row

end Web

open CategoryTheory Space

variable {X : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

namespace Bundle

namespace Step

variable [X.Admissible] {V : Bundle X m} {P : Bundle X p} {Q : Bundle X q}

variable (s : Step V P Q)

def webDelta (n : ℕ) : Web.Hom (Q.Hweb n) (V.Hweb (n+1)) where
  app φ := delta (extend_mem φ s.hi) (extend_mem φ s.hj) n
  comm φ x := (Hbase_delta s.hi s.hj s.split φ x).symm

def webRow : Web.Row (V.Hweb 0) (P.Hweb 0) (Q.Hweb 0) (V.Hweb 1) where
  i := HwebMap s.hi 0
  p := HwebMap s.hj 0
  δ := s.webDelta 0
  inj φ := (s.base φ).les.inj_zero
  exact₁ φ := (s.base φ).les.exact_b 0
  exact₂ φ := (s.base φ).les.exact_c 0
  surj φ := (s.base φ).surj 0
  good := s.good.good 0

include s

lemma shift_good (n : ℕ) :
    (V.Hweb (n+2)).Good ↔ (Q.Hweb (n+1)).Good :=
  (Web.good_iff (s.webDelta (n+1)) (fun φ => (s.base φ).bij n)).symm

lemma shift_zero (n : ℕ) (φ : A →+* B) :
    Subsingleton ((V.Hweb (n+2)).fiber φ) ↔ Subsingleton ((Q.Hweb (n+1)).fiber φ) :=
  (Ex.subsing_bij ((s.base φ).bij n)).symm

lemma shift_zero_all (n : ℕ) :
    (V.Hweb (n+2)).ZeroAll ↔ (Q.Hweb (n+1)).ZeroAll :=
  ⟨fun h => fun φ => (s.shift_zero n φ).mp (h φ),fun h => fun φ => (s.shift_zero n φ).mpr (h φ)⟩

end Step

variable [X.Projective] (V : Bundle X m)

lemma fibers_one (h : (V.Hweb 1).ZeroFields) : (V.Hweb 1).ZeroAll ∧ (V.Hweb 0).Good := by
  obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
  obtain ⟨_,_,_,Q',⟨t⟩⟩ := Q.exists_step
  obtain ⟨_,_,_,_,⟨u⟩⟩ := Q'.exists_step
  exact s.webRow.right t.webRow u.webRow h

lemma zeroAll_of_fields (n : ℕ) (h : (V.Hweb n).ZeroFields) : (V.Hweb n).ZeroAll := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    obtain ⟨_,_,_,_,⟨t⟩⟩ := Q.exists_step
    exact s.webRow.left t.webRow h
  | succ n ih =>
    cases n with
    | zero => exact (V.fibers_one h).1
    | succ n =>
      obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
      exact (s.shift_zero_all n).mpr (ih Q (fun φ => (s.shift_zero n φ).mp (h φ)))

lemma good_middle (n : ℕ) (g : (V.Hweb 0).Good)
    (lo : ∀ i < n, (V.Hweb (i+1)).ZeroAll)
    (hi : (V.Hweb (n+2)).ZeroAll) :
    (V.Hweb (n+1)).Good := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    exact s.webRow.good_d g (Q.fibers_one (Web.ZeroAll.fields ((s.shift_zero_all 0).mp hi))).2
  | succ n ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    exact (s.shift_good n).mpr (ih Q
      (s.webRow.good_q g (lo 0 (Nat.zero_lt_succ _)))
      (fun i h => (s.shift_zero_all i).mp (lo (i+1) (Nat.succ_lt_succ h)))
      ((s.shift_zero_all (n+1)).mp hi))

lemma subsingleton_of_fields (n : ℕ)
    (h : ∀ {F : Type} [Field F] (φ : A →+* F), Subsingleton ((V.base φ).H n)) :
    Subsingleton (V.H n) :=
  zeroAll_subsingleton (V.zeroAll_of_fields n h)

lemma concentration_of_fields (n : ℕ)
    (h : ∀ {F : Type} [Field F] (φ : A →+* F), (V.base φ).Concentrated n) :
    V.Concentrated n ∧ V.GoodBaseChange := by
  have van (i : ℕ) (hi : i ≠ n) : (V.Hweb i).ZeroAll :=
    V.zeroAll_of_fields i (fun φ => h φ i hi)
  refine ⟨fun i hi => zeroAll_subsingleton (van i hi), goodBaseChange_iff.mpr ?_⟩
  intro i
  obtain rfl | hi := eq_or_ne n i
  · cases n with
    | zero => exact (V.fibers_one (Web.ZeroAll.fields (van 1 (by decide)))).2
    | succ n =>
      exact V.good_middle n (Web.ZeroAll.good (van 0 (by omega))) (fun _ _ => van _ (by omega))
        (van _ (by omega))
  · exact Web.ZeroAll.good (van i hi.symm)

end Bundle

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/BC.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Cech

lemma bc_cochain {T : ι → X.Subspace} (a : Atlas T) (φ : A →+* B)
    (V : Bundle X m) (n : ℕ) : IsBC ((cxBase V T φ).f n) := by
  have := a.finite
  exact (IsBC.pi fun w : Word ι (n+1) =>
    (V.pull (meet T w).ι).isBC_Γbase (affine_meet a w) φ : _)

lemma bc_cech [Algebra A B] [Module.Flat A B] {T : ι → X.Subspace} (a : Atlas T)
    (V : Bundle X m) (n : ℕ) : IsBC (cBase V T (algebraMap A B) n) := by
  rw [cBase_eq]
  have h := (cxBase V T (algebraMap A B)).bc (bc_cochain a _ V) n
  exact h.square (equiv _ _ _).symm.toLinearMap (equiv _ _ _).symm.toLinearMap
    (fun x => by
      apply (equiv _ _ _).injective
      simp only [LinearEquiv.coe_coe, equiv_trans, LinearEquiv.apply_symm_apply])
    (equiv _ _ _).symm.bijective (equiv _ _ _).symm.bijective

end Cech

namespace Bundle

open Cech

lemma isBC_flat [X.Admissible] [Algebra A B] [Module.Flat A B]
    (V : Bundle X m) (n : ℕ) : IsBC (V.Hbase (algebraMap A B) n) :=
  (bc_cech (atlas_fam X) V n).square _ _ (toH_base (basic_fam X) (algebraMap A B))
    (toH_bijective V (atlas_fam X) n)
    (toH_bijective _ ((atlas_fam X).base _) n)

lemma good_field {F : Type} [Field F] {X : Space F} [X.Projective]
    (V : Bundle X m) : V.GoodBaseChange where
  finite := V.finite_H_field
  projective _ := inferInstance
  bc φ n :=
    let := φ.toAlgebra
    V.isBC_flat n

end Bundle

open TensorProduct in

lemma IsBC.injective_of_flat_source {M N : Type*} [AddCommGroup M] [Module A M] [Module.Flat A M]
    [AddCommGroup N] [Module B N] {φ : A →+* B} {f : M →ₛₗ[φ] N}
    (h : IsBC f) (inj : Injective φ) : Injective f := by
  let := φ.toAlgebra
  have hi := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    (Algebra.linearMap A B) inj
  intro x y e
  have : (1 : A) ⊗ₜ[A] x = (1 : A) ⊗ₜ[A] y := by
    apply hi
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    exact h.equiv.injective (by rw [IsBC.equiv_tmul, IsBC.equiv_tmul, e])
  simpa using congrArg (TensorProduct.lid A M) this

namespace Bundle

private lemma of_geometric [X.Admissible] (V : Bundle X m) (n : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      Subsingleton ((V.base φ).H n)) {F : Type} [Field F] (φ : A →+* F) :
    Subsingleton ((V.base φ).H n) := by
  let f := algebraMap F (AlgebraicClosure F)
  have inj : Injective ((V.base φ).Hbase f n) :=
    ((V.base φ).isBC_flat n).injective_of_flat_source f.injective
  have : Subsingleton (((V.base φ).base f).H n) := h (f.comp φ)
  exact inj.subsingleton

lemma subsingleton_of_fibers [X.Projective] (V : Bundle X m) (n : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      Subsingleton ((V.base φ).H n)) :
    Subsingleton (V.H n) :=
  V.subsingleton_of_fields n (V.of_geometric n h)

lemma of_fibers [X.Projective] (V : Bundle X m) (n : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      (V.base φ).Concentrated n) :
    V.Concentrated n ∧ V.GoodBaseChange :=
  V.concentration_of_fields n (fun φ i hi => V.of_geometric i (fun ψ => h ψ i hi) φ)

end Bundle

namespace Cech

lemma trans_seq {ν : Type} {Y : Space B} {Z : Space C}
    {T : ι → X.Subspace} {S : κ → Y.Subspace} {R : ν → Z.Subspace}
    {V : Bundle X m} {W : Bundle Y p} {U : Bundle Z q}
    {φ : A →+* B} {ψ : B →+* C}
    (a : (complex V T).Map φ (complex W S)) (b : (complex W S).Map ψ (complex U R))
    (n : ℕ) (x : HC V T n) :
    trans (a.seq b) n x = trans b n (trans a n x) := by
  apply (equiv U R n).injective
  rw [equiv_trans, equiv_trans, equiv_trans, Cx.Map.seq_h]

variable {Yb : Space B} {φ : A →+* B} {f : Yb ⟶ X.base φ}

lemma rel_bijective (hf : IsRelIso f) (V : Bundle X m) (T : ι → X.Subspace) (n : ℕ) :
    Bijective (fun x => cPull _ _ f n (cBase V T φ n x)) := by
  rw [cPull_eq,cBase_eq]
  simp_rw [← trans_seq]
  apply trans_bijective.mpr
  apply Cx.Map.h_bijective
  intro d
  exact ((Equiv.piCongrRight (fun w : Word ι (d+1) =>
    Equiv.ofBijective _ ((hf.pullHom (meet T w)).Γ_bijective (V.pull (meet T w).ι)))).bijective : _)

end Cech

namespace Space.IsRelIso

open Cech

variable {Yb : Space B} {φ : A →+* B} {f : Yb ⟶ X.base φ}

lemma chartAffine (hf : IsRelIso f) : ChartAffine f :=
  fun _ h => (hf.pullHom _).isAffine_iff.mp h.2

lemma H_bijective [X.Admissible] (hf : IsRelIso f) (V : Bundle X m) (n : ℕ) :
    Bijective (fun x => (V.base φ).Hpull f n (V.Hbase φ n x)) := by
  have := hf.chartAffine.admissible
  have a := atlas_fam X
  have e := (toH_bijective ((V.base φ).pull f) (atlas_pre a hf.chartAffine) n).comp
    (rel_bijective hf V (fam X) n)
  refine (congrArg Bijective (funext ?_)).mp e
  intro x
  change toH _ (Cech.pull (Cech.base (fam X) φ) f) _ _ = _
  rw [toH_pull (basic_base a.toBasicCover φ), toH_base a.toBasicCover, toH_fam]

lemma concentrated [X.Admissible] (hf : IsRelIso f)
    {V : Bundle X m} {i : ℕ} (h : ((V.base φ).pull f).Concentrated i) :
    V.Concentrated i :=
  fun n hn => have := h n hn; (hf.H_bijective V n).1.subsingleton

end Space.IsRelIso

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/BoxAffine.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace Paired

variable {M U V U' V' : Type*}
  [AddCommGroup M] [Module A M]
  [AddCommGroup U] [Module A U] [AddCommGroup U'] [Module A U']
  [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A V']

variable {u : M → U → U'} {v : M → V → V'}

omit [Module A U'] [Module A V'] in

lemma of_right (hu : Paired A u) (f : V →ₗ[A] U) (g : V' →+ U')
    (hf : Bijective f) (hg : Bijective g)
    (comm : ∀ x y, g (v x y) = u x (f y)) :
    Paired A v := by
  let a := LinearEquiv.ofBijective f hf
  let b := AddEquiv.ofBijective g hg
  refine hu.right a.symm.toLinearMap b.symm.toAddMonoidHom
    (fun x y => b.injective ?_) a.symm.bijective b.symm.bijective
  exact (b.apply_symm_apply _).trans ((comm x _).trans (congrArg (u x) (a.apply_symm_apply _))).symm

lemma sum_retract [Fintype ι] (hu : Paired A u)
    (i : ι → V →ₗ[A] U) (j : ι → V' →ₗ[A] U')
    (p : ι → U →ₗ[A] V) (q : ι → U' →ₗ[A] V')
    (pi : ∀ y, ∑ k, p k (i k y) = y)
    (qj : ∀ y, ∑ k, q k (j k y) = y)
    (ci : ∀ x y k, j k (v x y) = u x (i k y))
    (cp : ∀ x (y : ι → U), ∑ k, q k (u x (y k)) = v x (∑ k, p k (y k))) :
    Paired A v :=
  (Paired.pi (fun _ : ι => hu)).retract
    (LinearMap.pi i) (LinearMap.pi j).toAddMonoidHom
    (∑ k, (p k).comp (LinearMap.proj k))
    (∑ k, (q k).comp (LinearMap.proj k)).toAddMonoidHom
    (fun y => by rw [LinearMap.sum_apply]; exact pi _)
    (fun y => by rw [LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply]; exact qj _)
    (fun x y => funext (ci x y))
    (fun x y => by
      rw [LinearMap.toAddMonoidHom_coe, LinearMap.sum_apply, LinearMap.sum_apply]
      exact cp x y)

end Paired

namespace BoxAffine

def plain (f : Z ⟶ X) (g : Z ⟶ Y) (V : Bundle Y m) (s : V.sects)
    (r : (0 : Line X).sects) : (V.pull g).sects :=
  (⟨f.comap r.val, Line.mem_zero.mp (by
    simpa only [Line.pull_zero] using Line.comap_mem _ f r.property)⟩ : Z.Reg) • V.Γpull g s

def pair (f : Z ⟶ X) (g : Z ⟶ Y) (V : Bundle Y m) (L : Line X)
    (s : V.sects) (r : L.sects) : ((V.pull g).twist (L.pull f)).sects :=
  ⟨_, Bundle.smul_mem (Line.comap_mem _ f r.property) (V.Γpull g s).property⟩

variable {V : Bundle Y m}

private lemma untwist {U T : Type*} [AddCommGroup U] [Module A U]
    [AddCommGroup T] [Module B T] [Algebra A B]
    (l : B →ₗ[B] T) (hl : Bijective l) (f : U →ₛₗ[algebraMap A B] T) (hf : Bijective f) :
    ∃ v : U →ₗ[A] B, Bijective v ∧ ∀ x, f x = l (v x) := by
  let e := LinearEquiv.ofBijective l hl
  exact ⟨{ toFun := fun x => e.symm (f x)
           map_add' := fun _ _ => by rw [map_add,map_add]
           map_smul' := fun c x => by
            change _ = c • _
            rw [map_smulₛₗ, map_smul, algebraMap_smul] },
    e.symm.bijective.comp hf,fun x => (e.apply_symm_apply _).symm⟩

private lemma value [Algebra A B]
    (r : pt B ⟶ X.base (algebraMap A B)) (hr : IsRelIso r) :
    ∃ v : (0 : Line X).sects →ₗ[A] B, Bijective v ∧
      ∀ x, r.relComap x.val = algebraMap B (pt B).Fn (v x) := by
  let l := Algebra.linearMap B (pt B).Reg
  let a (x : (0 : Line X).sects) : X.Reg := ⟨x.val, Line.mem_zero.mp x.property⟩
  have bij : Bijective a :=
    ⟨fun _ _ h => Subtype.ext (congrArg (fun x : X.Reg => x.val) h), fun x =>
      ⟨⟨x.val,Line.mem_zero.mpr x.property⟩,rfl⟩⟩
  let f : (0 : Line X).sects →ₛₗ[algebraMap A B] (pt B).Reg :=
    { toFun := fun x => r.relReg (a x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨v,bv,hv⟩ := untwist l (pt_reg_bijective B) f (hr.relReg_bijective.comp bij)
  exact ⟨v,bv,fun x => congrArg (fun x : (pt B).Reg => x.val) (hv x)⟩

private def pullSect {φ : A →+* B} {T : Space B} (W : Bundle Z m)
    (j : T ⟶ Z.base φ) {W' : Bundle T m} (e : (W.base φ).pull j = W') :
    W.sects →+ W'.sects where
  toFun s := ⟨s.val.map j.relComap, by
    rw [← e]
    exact ((W.base φ).Γpull j (W.Γbase φ s)).property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma pullSect_bij {φ : A →+* B} {T : Space B} (W : Bundle Z m)
    (j : T ⟶ Z.base φ) (h : IsRelIso j) {W' : Bundle T m} (e : (W.base φ).pull j = W') :
    Bijective (pullSect W j e) := by
  subst W'
  exact h.Γ_bijective W

private lemma rel_f {φ : A →+* B} {T : Space B}
    (j : T ⟶ Z.base φ) (f : Z ⟶ X) (s : X.Fn) :
    j.relComap (f.comap s) = (j ≫ f.base φ).relComap s := rfl

private lemma plain_rel [Z.Admissible] [Y.Admissible]
    (acyc : V.Acyclic) (good : V.GoodBaseChange) (f : Z ⟶ X) (g : Z ⟶ Y)
    {φ : A →+* B} (r : pt B ⟶ X.base φ) (hr : IsRelIso r)
    (j : Y.base φ ⟶ Z.base φ) (hj : IsRelIso j)
    (fst : j ≫ f.base φ = toPt _ ≫ r)
    (snd : j ≫ g.base φ = 𝟙 _) :
    (V.pull g).Acyclic ∧ Paired A (plain f g V) := by
  let := φ.toAlgebra
  have e : ((V.pull g).base φ).pull j = V.base φ := by
    change (V.base φ).pull (j ≫ g.base φ) = _
    rw [snd]; rfl
  constructor
  · exact hj.concentrated (by rw [e]; exact acyc.base good φ)
  obtain ⟨v,bv,hv⟩ := value r hr
  refine ((Paired.iff_isBC (V.Γbase φ)).mpr (good.bc_sects φ)).flip.of_right
    v (pullSect _ j e) bv (pullSect_bij _ j hj e) ?_
  intro s x
  apply Subtype.ext
  apply Matrix.ext
  intro a b
  change j.relComap (f.comap x.val * g.comap (s.val a b)) =
    v x • Y.extend φ (s.val a b)
  rw [map_mul, rel_f, rel_f, fst, snd, Algebra.smul_def]
  change (toPt (Y.base φ)).comap (r.relComap x.val) * _ = _
  rw [hv]
  rfl

variable (e : Z ≅ X.prod Y)

private lemma plain_prod [Z.Admissible] [Y.Admissible]
    (aff : X.IsAffine) (acyc : V.Acyclic) (good : V.GoodBaseChange) :
    (V.pull (e.hom ≫ snd _ _)).Acyclic ∧
    Paired A (plain (e.hom ≫ fst _ _) (e.hom ≫ snd _ _) V) := by
  obtain ⟨B,_,φ,r,hr⟩ := aff.exists_relIso
  let u : Y.base φ ⟶ (X.prod Y).base φ := (toPt _ ≫ r).pair (𝟙 _)
  refine plain_rel acyc good _ _ r hr (u ≫ e.inv.base φ)
    ((hr.pair Y).post e.symm : _) ?_ ?_
  · change u ≫ (e.inv ≫ e.hom ≫ fst _ _).base φ = _
    rw [Iso.inv_hom_id_assoc]; rfl
  · change u ≫ (e.inv ≫ e.hom ≫ snd _ _).base φ = _
    rw [Iso.inv_hom_id_assoc]; rfl

open Bundle

variable {W : Bundle Z m} {L : Line Z} {a b : Z.Fn}

private lemma out_mem (W : Bundle Z m) (hb : b ∈ (-L).sects) :
    b • (1 : Matrix m m Z.Fn) ∈ (W.twist L).hom W := by
  rw [twist_left]
  exact Bundle.smul_mem hb W.one_mem

private def into (W : Bundle Z m) (ha : a ∈ L.sects) : W.sects →ₗ[A] (W.twist L).sects where
  toFun x := ⟨_, Bundle.smul_mem ha x.property⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' c x := Subtype.ext (smul_comm a c x.val)

private def out (W : Bundle Z m) (hb : b ∈ (-L).sects) : (W.twist L).sects →ₗ[A] W.sects where
  toFun x := ⟨b • x.val, by
    have h := Bundle.smul_mem hb x.property
    rwa [twist_twist, add_neg_cancel,twist_zero] at h⟩
  map_add' _ _ := Subtype.ext (smul_add ..)
  map_smul' c x := Subtype.ext (smul_comm b c x.val)

private lemma dual_retract [Fintype ι] (W : Bundle Z m) {a b : ι → Z.Fn}
    (ha : ∀ i, a i ∈ L.sects) (hb : ∀ i, b i ∈ (-L).sects)
    (h : ∑ i, a i * b i = 1) :
    SumRetract (W.twist L) W ∧ ∀ x, ∑ i, into W (ha i) (out W (hb i) x) = x := by
  refine ⟨⟨ι,inferInstance,_,_,fun i => out_mem W (hb i),
    fun i => Bundle.smul_mem (ha i) W.one_mem, ?_⟩, ?_⟩
  · simp_rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
    rw [← Finset.sum_smul, h, one_smul]
  · intro x
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, a i • b i • x.val = x.val
    simp_rw [smul_smul]
    rw [← Finset.sum_smul, h, one_smul]

private lemma twist (f : Z ⟶ X) (g : Z ⟶ Y)
    (h : (V.pull g).Acyclic ∧ Paired A (plain f g V))
    (aff : X.IsAffine) (L : Line X) :
    ((V.pull g).twist (L.pull f)).Acyclic ∧ Paired A (pair f g V L) := by
  obtain ⟨n,a,b,ha,hb,eq⟩ := aff.dual_line L
  have a' i := Line.comap_mem _ f (ha i)
  have b' i : f.comap (b i) ∈ (-(L.pull f)).sects := by
    rw [← Line.pull_neg]
    exact Line.comap_mem _ f (hb i)
  obtain ⟨r,k⟩ := dual_retract (V.pull g) a' b' (by simpa using congrArg f.comap eq)
  have ba i : b i ∈ (0-L).sects := by rw [zero_sub]; exact hb i
  have ab i : a i ∈ (L-0).sects := by rw [sub_zero]; exact ha i
  refine ⟨r.concentrated h.1, h.2.sum_retract
    (fun i => Line.Γmap (ba i)) (fun i => out _ (b' i))
    (fun i => Line.Γmap (ab i)) (fun i => into _ (a' i))
    ?_ k ?_ ?_⟩
  · intro x
    apply Subtype.ext
    simp only [Submodule.coe_sum, Line.Γmap_val, ← mul_assoc, ← Finset.sum_mul, eq, one_mul]
  · intro s x i
    apply Subtype.ext
    change f.comap (b i) • f.comap x.val • _ =
      f.comap (b i * x.val) • (V.Γpull g s).val
    rw [smul_smul, map_mul]
  · intro s x
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change ∑ i, f.comap (a i) • f.comap (x i).val • (V.Γpull g s).val =
      f.comap (∑ i, Line.Γmap (ab i) (x i)).val • (V.Γpull g s).val
    simp only [Submodule.coe_sum,Line.Γmap_val,map_sum,map_mul,smul_smul,Finset.sum_smul]

lemma via (L : Line Z) {s : Matrix m Unit Z.Fn} (hs : s ∈ W.sects) :
    s ∈ L.bundle.hom (W.twist L) := by
  rw [← Line.free_twist]
  exact twist_mem L hs

def pairBundle (f : Z ⟶ X) (g : Z ⟶ Y) (V : Bundle Y m) (L : Line X)
    (s : V.sects) (r : L.bundle.sects) : ((V.pull g).twist (L.pull f)).sects :=
  let x : (L.pull f).bundle.sects := L.bundle.Γpull f r
  Γmap (via (L.pull f) (V.Γpull g s).property) x

lemma pairBundle_sect (f : Z ⟶ X) (g : Z ⟶ Y) (L : Line X)
    (s : V.sects) (r : L.sects) :
    pairBundle f g V L s (L.sectsEquiv r) = pair f g V L s r := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change ((V.Γpull g s).val * (L.sectsEquiv r).val.map f.comap) i j =
    f.comap r.val * (V.Γpull g s).val i j
  simp [Matrix.mul_apply, mul_comm]

include e in

lemma affine_prod [Y.Admissible]
    (aff : X.IsAffine) (acyc : V.Acyclic) (good : V.GoodBaseChange)
    (L : Line X) {f : Z ⟶ X} {g : Z ⟶ Y}
    (hf : e.hom ≫ fst _ _ = f) (hg : e.hom ≫ snd _ _ = g) :
    ((V.pull g).twist (L.pull f)).Acyclic ∧ Paired A (pairBundle f g V L) := by
  subst f g
  have := aff.admissible
  have := Admissible.of_iso e.symm
  obtain ⟨a,p⟩ := twist _ _ (plain_prod e aff acyc good) aff L
  exact ⟨a,p.right L.sectsEquiv.toLinearMap (.id _)
    (fun _ _ => (pairBundle_sect ..).symm) L.sectsEquiv.bijective bijective_id⟩

end BoxAffine

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Kunneth.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable {X Y Z : Space A}

variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]

variable {ι κ : Type}

namespace BoxK

open Bundle

def obj (L : Line X) (V : Bundle Y m) : Bundle (X.prod Y) m :=
  (V.pull (snd X Y)).twist (L.pull (fst X Y))

variable (L : Line X) {V : Bundle Y m} {W : Bundle Y p}

lemma act {f : Matrix p m Y.Fn} (h : f ∈ V.hom W) :
    f.map (snd X Y).comap ∈ (obj L V).hom (obj L W) :=
  twist_mem _ (comap_mem _ h)

lemma sect (s : V.sects) :
    s.val.map (snd X Y).comap ∈ (L.bundle.pull (fst X Y)).hom (obj L V) :=
  (BoxAffine.via (L.pull (fst X Y)) (V.Γpull (snd X Y) s).property : _)

def cross (n : ℕ) (s : V.sects) : L.H n →ₗ[A] (obj L V).H n :=
  (Hmap (sect L s) n).comp (L.bundle.Hpull (fst X Y) n)

def Works (V : Bundle Y m) (n : ℕ) : Prop :=
  Paired A (fun s : V.sects => fun x => cross L n s x)

lemma cross_map {f : Matrix p m Y.Fn} (h : f ∈ V.hom W)
    (n : ℕ) (s : V.sects) (x : L.H n) :
    Hmap (act L h) n (cross L n s x) = cross L n (Γmap h s) x := by
  unfold cross
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← Hmap_mul]
  exact DFunLike.congr_fun (Hmap_congr _ _ (Matrix.map_mul ..).symm) _

lemma cross_base [X.Admissible] [Y.Admissible]
    (φ : A →+* B) (n : ℕ) (s : V.sects) (x : L.H n) :
    (obj L V).Hbase φ n (cross L n s x) =
      cross (L.base φ) n (V.Γbase φ s) (L.Hbase φ n x) := by
  unfold cross
  rw [LinearMap.comp_apply, Hbase_Hmap, Hbase_Hpull]
  rfl

section Comparison

open Cech

private def cx (T : ι → X.Subspace) (s : V.sects) :
    (Cech.complex L.bundle T).Hom (Cech.complex (obj L V) (Cech.pull T (fst X Y))) :=
  (cxPull L.bundle T (fst X Y)).seq (cxMap _ (sect L s))

private lemma local_affine [Y.Admissible]
    (ha : V.Acyclic) (hg : V.GoodBaseChange) (U : X.Subspace) (aff : U.space.IsAffine) :
    ((obj L V).pull (U.pull (fst X Y)).ι).Acyclic ∧
      Paired A (BoxAffine.pairBundle (U.pullHom (fst X Y))
        ((U.pull (fst X Y)).ι ≫ snd X Y) V (L.pull U.ι)) :=
  (BoxAffine.affine_prod (U.prodLeftIso Y).symm aff ha hg (L.pull U.ι) rfl rfl : _)

private lemma paired_cx [Y.Admissible] (ha : V.Acyclic) (hg : V.GoodBaseChange)
    {T : ι → X.Subspace} (a : Atlas T) (n : ℕ) :
    Paired A (fun s : V.sects => fun x => (cx L T s).f n x) := by
  have := a.finite
  exact (Paired.pi fun w : Word ι (n+1) =>
    (local_affine L ha hg _ (affine_meet a w)).2 : _)

private lemma paired_cech [Y.Admissible] (ha : V.Acyclic) (hg : V.GoodBaseChange)
    {T : ι → X.Subspace} (a : Atlas T) (n : ℕ) :
    Paired A (fun s : V.sects => fun x =>
      cMap _ (sect L s) n (cPull L.bundle T (fst X Y) n x)) := by
  have := hg.projective_sects
  simp_rw [cPull_eq, cMap_eq, ← trans_seq]
  exact (Cx.paired_h (cx L T) (paired_cx L ha hg a) n).of_right
    (equiv _ _ _).toLinearMap (equiv _ _ _).toLinearMap.toAddMonoidHom
    (equiv _ _ _).bijective (equiv _ _ _).bijective
    (fun s x => equiv_trans (cx L T s) x)

lemma works_good [X.Admissible] [Y.Admissible]
    (ha : V.Acyclic) (hg : V.GoodBaseChange) (n : ℕ) : Works L V n := by
  have a := atlas_fam X
  have b := basic_pull a.toBasicCover (fst X Y)
  refine (paired_cech L ha hg a n).right (toH _ _ _) (toH _ _ _).toAddMonoidHom
    (fun s x => ?_) (toH_bijective _ a n)
    (toH_bijective_of_acyclic b (fun w => (local_affine L ha hg _ (affine_meet a w)).1) n)
  rw [LinearMap.toAddMonoidHom_coe,toH_map b, toH_pull a.toBasicCover]
  rfl

end Comparison

open TensorProduct

variable {L} {n : ℕ}

def pairedLinear {M U P : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup U] [Module A U]
    [AddCommGroup P] [Module A P] (f : M → U →ₗ[A] P)
    (h : Paired A (fun x y => f x y)) :
    (M ⊗[A] U) ≃ₗ[A] P :=
  { Paired.equiv h with
    map_smul' := by
      intro a z
      change Paired.equiv h (a • z) = a • Paired.equiv h z
      induction z using TensorProduct.inductionWithZero with
      | zero => simp only [smul_zero,map_zero]
      | add _ _ ih ih' => rw [smul_add,map_add,map_add,ih,ih',smul_add]
      | tmul x y =>
        rw [← tmul_smul, Paired.equiv_tmul, Paired.equiv_tmul]
        exact (f x).map_smul a y }

def Works.equiv (h : Works L V n) :
    (V.sects ⊗[A] L.H n) ≃ₗ[A] (obj L V).H n :=
  pairedLinear (cross L n) h

lemma Works.equiv_tmul (h : Works L V n) (s : V.sects) (x : L.H n) :
    h.equiv (s ⊗ₜ x) = cross L n s x :=
  Paired.equiv_tmul h s x

lemma Works.left_zero (h : Works L V n) (hz : Subsingleton (L.H n)) :
    Subsingleton ((obj L V).H n) :=
  h.equiv.surjective.subsingleton

lemma Works.right_zero [Y.Admissible] (h : Works L V n) (hz : Subsingleton (V.H 0)) :
    Subsingleton ((obj L V).H n) :=
  have := V.toH0_bijective.1.subsingleton
  h.equiv.surjective.subsingleton

variable [X.Admissible] [Y.Admissible]

lemma concentrated_good {i : ℕ}
    (h : L.Concentrated i) (ha : V.Acyclic) (hg : V.GoodBaseChange) :
    (obj L V).Concentrated i :=
  fun n hn => (works_good L ha hg n).left_zero (h n hn)

private lemma bc_tensor {M U P M' U' P' : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup U] [Module A U]
    [AddCommGroup P] [Module A P]
    [AddCommGroup M'] [Module B M'] [AddCommGroup U'] [Module B U']
    [AddCommGroup P'] [Module B P'] {φ : A →+* B}
    {f : M →ₛₗ[φ] M'} {g : U →ₛₗ[φ] U'} {k : P →ₛₗ[φ] P'}
    (hf : IsBC f) (hg : IsBC g)
    (e : (M ⊗[A] U) ≃ₗ[A] P) (e' : (M' ⊗[B] U') ≃ₗ[B] P')
    (h : ∀ x y, k (e (x ⊗ₜ y)) = e' (f x ⊗ₜ g y)) :
    IsBC k := by
  refine (hf.tensorSL_bc hg).square e.toLinearMap e'.toLinearMap ?_ e.bijective e'.bijective
  intro z
  induction z using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | tmul => rw [IsBC.tensorSL_tmul]; exact (h ..).symm

lemma good (h : L.GoodBaseChange) (ha : V.Acyclic) (hg : V.GoodBaseChange) :
    (obj L V).GoodBaseChange where
  finite d :=
    have : Module.Finite A (L.H d) := h.finite d
    have := hg.finite_sects
    Module.Finite.equiv (works_good L ha hg d).equiv
  projective d :=
    have : Module.Projective A (L.H d) := h.projective d
    have := hg.projective_sects
    Module.Projective.of_equiv (works_good L ha hg d).equiv
  bc φ d := by
    have w := works_good L ha hg d
    have w' := works_good (L.base φ) (ha.base hg φ) (hg.base φ) d
    have b : IsBC (L.Hbase φ d) := h.bc φ d
    refine bc_tensor (hg.bc_sects φ) b w.equiv w'.equiv ?_
    intro x y
    rw [w.equiv_tmul, cross_base]
    exact (w'.equiv_tmul _ _).symm

end BoxK

namespace BoxK

open Bundle

variable [X.Admissible] [Y.Projective]

variable {L : Line X} {V : Bundle Y m} {P : Bundle Y p} {Q : Bundle Y q}

lemma stepLES (L : Line X) (s : Step V P Q) :
    LES (Hmap (act L s.hi)) (Hmap (act L s.hj)) (delta (act L s.hi) (act L s.hj)) :=
  Bundle.les _ _ (s.split.map _)

lemma low (V : Bundle Y m) (n : ℕ) (h : ∀ i ≤ n, Subsingleton (L.H i)) :
    Subsingleton ((obj L V).H n) := by
  induction n generalizing m with
  | zero =>
    obtain ⟨_,_,_,_,⟨s⟩⟩ := V.exists_step
    have := (works_good L s.acyclic s.good 0).left_zero (h _ le_rfl)
    exact (stepLES L s).inj_zero.subsingleton
  | succ n ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    exact Ex.subsing ((stepLES L s).exact_a n)
      (ih Q (fun i hi => h i (Nat.le_succ_of_le hi)))
      ((works_good L s.acyclic s.good _).left_zero (h _ le_rfl))

lemma step_inj (s : Step V P Q) {n : ℕ} (h : ∀ i < n, Subsingleton (L.H i)) :
    Injective (Hmap (act L s.hi) n) := by
  cases n with
  | zero => exact (stepLES L s).inj_zero
  | succ n => exact Ex.inj ((stepLES L s).exact_a n) (low Q n (fun i hi => h i (by omega)))

lemma critical (V : Bundle Y m) (n : ℕ) [Module.Flat A (L.H n)]
    (h : ∀ i < n, Subsingleton (L.H i)) : Works L V n := by
  obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
  obtain ⟨_,_,_,_,⟨t⟩⟩ := Q.exists_step
  have hs := Paired.flip (works_good L s.acyclic s.good n)
  have ht := Paired.flip (works_good L t.acyclic t.good n)
  exact Paired.flip (hs.kernel ht (Γmap s.hi) ((Γmap t.hi).comp (Γmap s.hj))
    (Hmap (act L s.hi) n).toAddMonoidHom
    ((Hmap (act L t.hi) n).comp (Hmap (act L s.hj) n)).toAddMonoidHom
    (Γmap_injective s.hi s.split.mono)
    (step_inj s h)
    ((Γmap_exact s.hi s.hj s.split).comp_injective (Γmap t.hi) (Γmap_injective t.hi t.split.mono) (map_zero _))
    (((stepLES L s).exact_b n).comp_injective (Hmap (act L t.hi) n) (step_inj t h) (map_zero _))
    (fun x y => cross_map L s.hi n y x)
    (fun x y => by
      rw [LinearMap.toAddMonoidHom_coe,LinearMap.comp_apply,cross_map L s.hj, cross_map L t.hi]
      rfl))

private lemma step_surj (s : Step V P Q) (z : Subsingleton (V.H 1)) :
    Surjective (Γmap s.hj) := by
  intro x
  obtain ⟨y,hy⟩ := Ex.surj (s.les.exact_c 0) z (Q.toH0 x)
  obtain ⟨y,rfl⟩ := P.toH0_bijective.2 y
  rw [Hmap_toH0] at hy
  exact ⟨y,Q.toH0_bijective.1 hy⟩

omit [X.Admissible] in

private lemma surj_critical (s : Step V P Q) (z : Subsingleton (V.H 1))
    (n : ℕ) (w : Works L Q n) :
    Surjective (Hmap (act L s.hj) n) := by
  intro x
  obtain ⟨y,rfl⟩ := w.equiv.surjective x
  induction y using TensorProduct.inductionWithZero with
  | zero => exact ⟨0,by rw [map_zero,w.equiv.map_zero]⟩
  | add _ _ h k =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    exact ⟨x+y,by rw [map_add,map_add,hx,hy]⟩
  | tmul x y =>
    obtain ⟨x,rfl⟩ := step_surj s z x
    rw [w.equiv_tmul]
    exact ⟨_,cross_map L s.hj n x y⟩

lemma shift_zero {n : ℕ} (h : L.Concentrated n) [Module.Flat A (L.H n)]
    (d : ℕ) (z : Subsingleton (V.H d)) :
    Subsingleton ((obj L V).H (n+d)) := by
  induction d generalizing m with
  | zero => exact (critical V n (fun i hi => h i hi.ne)).right_zero z
  | succ d ih =>
    obtain ⟨_,_,_,Q,⟨s⟩⟩ := V.exists_step
    have l := stepLES L s
    have hd := Ex.surj (l.exact_a (n+d))
      (concentrated_good h s.acyclic s.good _ (by omega))
    cases d with
    | zero =>
      have all (x : (obj L V).H (n+1)) : x = 0 := by
        obtain ⟨y,rfl⟩ := hd x
        exact (l.exact_c n y).mpr
          (surj_critical s z n (critical Q n (fun i hi => h i hi.ne)) y)
      exact ⟨fun x y => (all x).trans (all y).symm⟩
    | succ d =>
      have := ih ((Ex.subsing_bij (s.bij d)).mpr z)
      exact hd.subsingleton

lemma concentrated {i j : ℕ} (h : L.Concentrated i) [Module.Flat A (L.H i)]
    (k : V.Concentrated j) : (obj L V).Concentrated (i+j) := by
  intro n hn
  rcases lt_or_ge n i with hni | hni
  · exact low V n (fun d hd => h d (by omega))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hni
    exact shift_zero h d (k d (by omega))

end BoxK

namespace Line

variable {L : Line X} {M : Line Y}

lemma Polar.outerProduct (h : L.Polar) (k : M.Polar) :
    (L.pull (fst X Y) + M.pull (snd X Y)).Polar := by
  have := h.ample.admissible
  have := k.ample.admissible
  obtain ⟨i,hi⟩ := h.positive
  obtain ⟨j,hj⟩ := k.positive
  refine ⟨h.ample.outerProduct k.ample, max i j, fun n hn => ?_⟩
  rw [smul_add, ← pull_nsmul, ← pull_nsmul]
  obtain ⟨ha,hg⟩ := hi n (le_trans (le_max_left _ _) hn)
  obtain ⟨ka,kg⟩ := hj n (le_trans (le_max_right _ _) hn)
  exact ⟨(BoxK.concentrated_good (L := n • L) ha ka kg : _),
    (BoxK.good (L := n • L) hg ka kg : _)⟩

variable [X.Projective] [Y.Projective]

lemma Concentrated.outerProduct {i j : ℕ} (h : L.Concentrated i) (k : M.Concentrated j)
    [Module.Flat A (L.H i)] :
    (L.pull (fst X Y) + M.pull (snd X Y)).Concentrated (i+j) :=
  (BoxK.concentrated (L := L) h k : _)

lemma Vanishes.outerProduct_left (h : L.Vanishes) (M : Line Y) :
    (L.pull (fst X Y) + M.pull (snd X Y)).Vanishes :=
  fun n => (BoxK.low (L := L) M.bundle n (fun i _ => h i) : _)

lemma Vanishes.outerProduct_right (h : M.Vanishes) (L : Line X) :
    (L.pull (fst X Y) + M.pull (snd X Y)).Vanishes := by
  let e : X.prod Y ≅ Y.prod X :=
    { hom := (snd _ _).pair (fst _ _)
      inv := (snd _ _).pair (fst _ _)
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rw [add_comm]
  exact ((h.outerProduct_left L).pull e : _)

end Line

namespace Line

section

private lemma pull_sum_aux {X Y : Space A} (f : Y ⟶ X) {ι : Type} [Fintype ι]
    (L : ι → Line X) :
    (∑ i, L i).pull f = ∑ i, (L i).pull f :=
  map_sum ({ toFun := fun L => L.pull f
             map_zero' := pull_zero _
             map_add' := fun _ _ => pull_add .. } : Line X →+ Line Y) _ _

private lemma index [Fintype ι] [Fintype κ] {X : ι → Space A}
    (L : ∀ i, Line (X i)) (e : κ ≃ ι) :
    ∑ i, (L i).pull (Space.proj X i) =
      (∑ j, (L (e j)).pull (Space.proj (fun i => X (e i)) j)).pull (piIndexIso e X).hom := by
  rw [pull_sum_aux, ← e.sum_comp (fun i => (L i).pull (Space.proj X i))]
  rfl

private lemma option [Fintype ι] {X : Option ι → Space A}
    (L : ∀ i, Line (X i)) :
    ∑ i, (L i).pull (Space.proj X i) =
      ((L none).pull (fst _ _) +
        (∑ j, (L (some j)).pull (Space.proj (fun i => X (some i)) j)).pull (snd _ _)).pull
        (piOptionIso X).hom := by
  rw [Fintype.sum_option, pull_add, pull_sum_aux, pull_sum_aux]
  rfl

lemma polar_pi [Fintype ι] {X : ι → Space A} (L : ∀ i, Line (X i)) (h : ∀ i, (L i).Polar) :
    (∑ i, (L i).pull (Space.proj X i)).Polar := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih X L h
    let := Fintype.ofEquiv _ e.symm
    rw [index L e]
    exact (ih (fun i => L (e i)) (fun i => h _)).pull _
  · intro X L h
    simpa using (polar_zero_pt A).pull (piEmptyIso X)
  · intro α _ ih X L h
    rw [option]
    exact ((h none).outerProduct (ih (fun i => L (some i)) (fun i => h _))).pull _

private lemma pi_projective [Fintype ι] {X : ι → Space A} (h : ∀ i, (X i).Projective) :
    (Space.pi X).Projective := by
  choose L hl using fun i => (h i).exists_polar
  exact (polar_pi L hl).projective

lemma concentrated_pi {F : Type} [Field F] [Fintype ι] {X : ι → Space F}
    [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (n : ι → ℕ) (h : ∀ i, (L i).Concentrated (n i)) :
    (∑ i, (L i).pull (Space.proj X i)).Concentrated (∑ i, n i) := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih X hp L n h
    let := Fintype.ofEquiv _ e.symm
    have : ∀ i, (X (e i)).Projective := fun _ => hp _
    rw [index L e, ← e.sum_comp n]
    exact (ih (fun i => L (e i)) (fun i => n (e i)) (fun i => h _)).pull _
  · intro X hp L n h
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have aff : (Space.pi X).IsAffine := (IsAffine.pt F).of_iso (piEmptyIso X).symm
    exact acyclic_of_affine _ aff
  · intro α _ ih X hp L n h
    have htail : ∀ i, (X (some i)).Projective := fun _ => hp _
    have := pi_projective htail
    rw [option, Fintype.sum_option]
    exact ((h none).outerProduct (ih (fun i => L (some i)) (fun i => n (some i))
      (fun i => h _))).pull _

lemma vanishes_pi [Fintype ι] {X : ι → Space A} [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (j : ι) (h : (L j).Vanishes) :
    (∑ i, (L i).pull (Space.proj X i)).Vanishes := by
  revert ι
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro α β _ e ih X hp L j h
    let := Fintype.ofEquiv _ e.symm
    have : ∀ i, (X (e i)).Projective := fun _ => hp _
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [index L e]
    exact (ih (fun i => L (e i)) i h).pull _
  · intro X hp L i
    exact isEmptyElim i
  · intro α _ ih X hp L j h
    have htail : ∀ i, (X (some i)).Projective := fun _ => hp _
    have := pi_projective htail
    rw [option]
    apply Vanishes.pull
    cases j with
    | none => exact h.outerProduct_left _
    | some i => exact (ih (fun i => L (some i)) i h).outerProduct_right _

end

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Proof.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower.AG

theorem cohigher : Cohigher where
  flat V n _ _ := V.isBC_flat n
  field V := V.good_field
  of_fibers V := V.of_fibers
  subsingleton_of_fibers V := V.subsingleton_of_fibers
  polarized_outerProduct := Line.Polar.outerProduct
  polarized_pi := Line.polar_pi
  concentrated_outerProduct h k := Line.Concentrated.outerProduct h k
  concentrated_pi := Line.concentrated_pi
  vanishes_outerProduct _ _ h := h.elim (fun z => z.outerProduct_left _) (fun z => z.outerProduct_right _)
  vanishes_pi := Line.vanishes_pi

end Conjectures.Bsd.SeedEcTower.AG

end

end
